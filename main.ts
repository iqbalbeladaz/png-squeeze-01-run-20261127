// PNG Squeeze — a lossless screenshot compressor for make.fun
// (bounty png-squeeze-01-run-20261127).
//
// A run takes /input/i001..i008/image.png — stored PNGs of 1280x720 RGBA
// screenshots — and writes /output/<id>/image.png, the same pixels in the
// fewest bytes we can manage without losing a single channel value,
// including the colour of fully transparent pixels.
//
// What happens to each picture, in order:
//   * The stored PNG is decoded to a plain RGBA raster.
//   * Every lossless shape the raster can wear is auditioned — an indexed
//     palette when there are at most 256 distinct colours, grey, grey plus
//     alpha, RGB, RGBA, and grey/RGB with one transparent key colour —
//     each under a handful of per-row filter plans (one fixed filter for
//     the whole picture, the filter with the smallest signed sum per row,
//     the filter with the fewest repeated byte pairs per row, and a
//     per-row brute force that prices each filter with a real zlib level 1
//     pass over the 32 KiB written just before it). The shape whose
//     filtered bytes zlib level 6 squeezes smallest wins.
//   * The winner is re-encoded with a hand-rolled zopfli-flavoured
//     deflate: LZ77 matches found through hash chains, optimal parsing
//     run twice per 256 KiB block (once priced by the fixed Huffman code,
//     once priced by the code the first pass's tokens imply), fresh
//     length-limited dynamic Huffman codes per block, fixed blocks when
//     they come out shorter, and plain zlib level 9 kept whenever it
//     beats our own stream.
//
// Nothing here depends on the clock, on chance, or on anything outside the
// input and output directories: the amount of work is fixed, so two runs
// produce byte-identical files. Node 22 built-ins only; the file is
// erasable TypeScript only.

import { deflateSync, inflateSync } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Small utilities: CRC-32, Adler-32, PNG signature
// ---------------------------------------------------------------------------

const PNG_MAGIC = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const BYTES_PER_PIXEL = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TAB = (() => {
  const tab = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    tab[n] = c;
  }
  return tab;
})();

function crcOf(bytes, from = 0, to = bytes.length) {
  let c = -1;
  for (let i = from; i < to; i++) c = CRC_TAB[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adlerOf(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const stop = Math.min(bytes.length, i + 5552);
    for (; i < stop; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const tagBytes = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

// ---------------------------------------------------------------------------
// Deflate tables (RFC 1951 length / distance codes)
// ---------------------------------------------------------------------------

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Lookups indexed by match length / distance.
const LEN_SYM = new Uint16Array(259);
const LEN_EBITS = new Uint8Array(259);
const LEN_EVAL = new Uint16Array(259);
for (let s = 0; s < 29; s++) {
  const hi = s === 28 ? 259 : LEN_BASE[s + 1];
  for (let l = LEN_BASE[s]; l < hi; l++) {
    LEN_SYM[l] = 257 + s;
    LEN_EBITS[l] = LEN_EXTRA[s];
    LEN_EVAL[l] = l - LEN_BASE[s];
  }
}
const DIST_SYM = new Uint8Array(32769);
const DIST_EBITS = new Uint8Array(32769);
const DIST_EVAL = new Uint16Array(32769);
for (let s = 0; s < 30; s++) {
  const hi = s === 29 ? 32769 : DIST_BASE[s + 1];
  for (let d = DIST_BASE[s]; d < hi; d++) {
    DIST_SYM[d] = s;
    DIST_EBITS[d] = DIST_EXTRA[s];
    DIST_EVAL[d] = d - DIST_BASE[s];
  }
}

// The fixed Huffman code's lengths, and its canonical codes (computed
// below, once canonical() exists).
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

// Tuning of the optimal parser. All of it is fixed work, never the clock.
const BLOCK_BYTES = 262144; // raw bytes per deflate block
const CHAIN_LIMIT = 64; // hash-chain candidates visited per position
const GOOD_MATCH = 32; // stop the chain walk at a match this long

// ---------------------------------------------------------------------------
// Huffman codes
// ---------------------------------------------------------------------------

// Optimal (unlimited) Huffman code lengths for `freq`, by the two-queue
// method. Deterministic: equal weights break ties by the lower symbol.
function huffmanLengths(freq) {
  const n = freq.length;
  const live = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) live.push(s);
  const out = new Uint8Array(n);
  if (live.length === 0) return out;
  if (live.length === 1) {
    out[live[0]] = 1;
    return out;
  }
  live.sort((a, b) => freq[a] - freq[b] || a - b);
  const m = live.length;
  const total = 2 * m - 1;
  const weight = new Float64Array(total);
  const parent = new Int32Array(total).fill(-1);
  for (let i = 0; i < m; i++) weight[i] = freq[live[i]];
  let leaf = 0; // next leaf of `live`, already sorted by weight
  let inner = m; // next internal node
  let node = m; // next free node slot
  for (let k = 0; k < m - 1; k++) {
    const pick = () => {
      if (inner >= node || (leaf < m && weight[leaf] <= weight[inner])) return leaf++;
      return inner++;
    };
    const a = pick();
    const b = pick();
    parent[a] = node;
    parent[b] = node;
    weight[node] = weight[a] + weight[b];
    node++;
  }
  for (let i = 0; i < m; i++) {
    let depth = 0;
    let p = i;
    while (parent[p] !== -1) {
      p = parent[p];
      depth++;
    }
    out[live[i]] = depth;
  }
  return out;
}

// Length-limited Huffman lengths: build the optimal tree, and while some
// code is longer than `cap`, lift the small frequencies onto a rising floor
// and rebuild. A plain Huffman tree over the lifted frequencies is a
// complete prefix code by construction, so the result is always valid; the
// floor doubling converges (equal frequencies give a balanced tree whose
// depth is at most ceil(log2(n))).
function cappedLengths(freq, cap) {
  let f = freq;
  let lens = huffmanLengths(f);
  for (let floor = 2; floor <= 1 << 24; floor *= 2) {
    let longest = 0;
    for (let i = 0; i < lens.length; i++) if (lens[i] > longest) longest = lens[i];
    if (longest <= cap) return lens;
    const lifted = new Uint32Array(f.length);
    for (let i = 0; i < f.length; i++) lifted[i] = f[i] === 0 ? 0 : Math.max(f[i], floor);
    f = lifted;
    lens = huffmanLengths(f);
  }
  return lens;
}

// Canonical Huffman codes for a lengths array.
function canonical(lens) {
  let longest = 0;
  for (let i = 0; i < lens.length; i++) if (lens[i] > longest) longest = lens[i];
  const perLen = new Uint16Array(longest + 1);
  for (let i = 0; i < lens.length; i++) if (lens[i]) perLen[lens[i]]++;
  const next = new Uint16Array(longest + 1);
  let code = 0;
  for (let b = 1; b <= longest; b++) {
    code = (code + perLen[b - 1]) << 1;
    next[b] = code;
  }
  const codes = new Uint16Array(lens.length);
  for (let i = 0; i < lens.length; i++) if (lens[i]) codes[i] = next[lens[i]]++;
  return { codes, longest };
}

function flipBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}

// Give an alphabet at least two used symbols, so the Huffman code is
// complete: a lone symbol would take a length-1 code some decoders reject,
// and an empty alphabet has no code at all.
function padAlphabet(freq) {
  let used = 0;
  for (let i = 0; i < freq.length; i++) if (freq[i] > 0) used++;
  if (used === 0) {
    freq[0] = 1;
    freq[1] = 1;
  } else if (used === 1) {
    for (let i = 0; i < freq.length; i++) {
      if (freq[i] === 0) {
        freq[i] = 1;
        break;
      }
    }
  }
}

const FIXED_LIT_CODES = canonical(FIXED_LIT_LEN).codes;

// ---------------------------------------------------------------------------
// Bit sink
// ---------------------------------------------------------------------------

class BitSink {
  constructor(hint) {
    this.buf = new Uint8Array(Math.max(1024, hint));
    this.pos = 0;
    this.acc = 0;
    this.nbits = 0;
  }
  grow() {
    const bigger = new Uint8Array(this.buf.length * 2);
    bigger.set(this.buf);
    this.buf = bigger;
  }
  put(v, len) {
    if (len === 0) return;
    this.acc |= v << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  putCode(code, len) {
    this.put(flipBits(code, len), len);
  }
  bytes() {
    if (this.nbits > 0) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc = 0;
      this.nbits = 0;
    }
    return this.buf.subarray(0, this.pos);
  }
}

// ---------------------------------------------------------------------------
// Optimal parsing (LZ77) and block writing
// ---------------------------------------------------------------------------

// Parse `data[start, end)` into LZ77 tokens of minimum total cost under
// the given Huffman lengths. `head`/`chain` are the LZ77 hash chains over
// the whole stream and live across calls, so a match may reach back into
// an earlier block (up to 32 KiB); only the dynamic-programming tables
// reset per block. Returns parallel arrays: sym (literal byte or length
// symbol), dst (distance, 0 for a literal), len (match length, 0 for a
// literal).
function optimalParse(data, start, end, litLen, distLen, head, chain) {
  const n = end - start;
  // Costs under the given Huffman lengths. A symbol the previous pass
  // never used has length 0, which would price it as free and wreck the
  // parse (a block of pure matches leaves every literal at length 0);
  // fall back to the fixed code's length for those, as the first pass does.
  const litCost = new Float64Array(256);
  for (let b = 0; b < 256; b++) litCost[b] = litLen[b] || FIXED_LIT_LEN[b];
  const lenCost = new Float64Array(259);
  for (let L = 3; L <= 258; L++) lenCost[L] = (litLen[LEN_SYM[L]] || FIXED_LIT_LEN[LEN_SYM[L]]) + LEN_EBITS[L];
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) distCost[d] = (distLen[DIST_SYM[d]] || 5) + DIST_EBITS[d];

  const cost = new Float64Array(n + 1);
  const back = new Int32Array(n + 1);
  const takeLen = new Uint16Array(n + 1);
  const takeDist = new Uint16Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const candLen = new Int16Array(256);
  const candDist = new Int32Array(256);

  for (let p = start, i = 0; p < end; p++, i++) {
    const here = cost[i];
    const asLit = here + litCost[data[p]];
    if (asLit < cost[i + 1]) {
      cost[i + 1] = asLit;
      back[i + 1] = i;
      takeLen[i + 1] = 0;
    }
    if (p + 3 <= end) {
      const h = ((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & 32767;
      let cand = head[h];
      let best = 2;
      let found = 0;
      const capLen = end - p < 258 ? end - p : 258;
      let steps = 0;
      while (cand !== -1 && steps < CHAIN_LIMIT) {
        steps++;
        const dist = p - cand;
        if (dist > 32768) break;
        // The chain is in recency order, so distances grow as we walk; a
        // candidate only matters when its match beats the best so far.
        if (
          data[cand] === data[p] &&
          data[cand + 1] === data[p + 1] &&
          data[cand + 2] === data[p + 2] &&
          data[cand + best] === data[p + best]
        ) {
          let l = 3;
          while (l < capLen && data[cand + l] === data[p + l]) l++;
          if (l > best) {
            best = l;
            if (found < 256) {
              candLen[found] = l;
              candDist[found] = dist;
              found++;
            }
            if (l >= GOOD_MATCH || l === capLen) break;
          }
        }
        cand = chain[cand];
      }
      for (let k = 0; k < found; k++) {
        const L = candLen[k];
        const c = here + lenCost[L] + distCost[candDist[k]];
        const j = i + L;
        if (c < cost[j]) {
          cost[j] = c;
          back[j] = i;
          takeLen[j] = L;
          takeDist[j] = candDist[k];
        }
      }
    }
    if (p + 2 < data.length) {
      const h = ((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & 32767;
      chain[p] = head[h];
      head[h] = p;
    }
  }

  const sym = new Uint16Array(n);
  const dst = new Uint16Array(n);
  const len = new Uint16Array(n);
  let count = 0;
  let j = n;
  while (j > 0) {
    const i = back[j];
    const L = takeLen[j];
    if (L === 0) {
      sym[count] = data[start + i];
      dst[count] = 0;
      len[count] = 0;
    } else {
      sym[count] = LEN_SYM[L];
      dst[count] = takeDist[j];
      len[count] = L;
    }
    count++;
    j = i;
  }
  for (let a = 0, b = count - 1; a < b; a++, b--) {
    let t = sym[a];
    sym[a] = sym[b];
    sym[b] = t;
    t = dst[a];
    dst[a] = dst[b];
    dst[b] = t;
    t = len[a];
    len[a] = len[b];
    len[b] = t;
  }
  return { sym, dst, len, count };
}

function tallyTokens(tokens, litFreq, distFreq) {
  litFreq.fill(0);
  distFreq.fill(0);
  const { sym, dst, len, count } = tokens;
  for (let k = 0; k < count; k++) {
    litFreq[sym[k]]++;
    if (len[k] !== 0) distFreq[DIST_SYM[dst[k]]]++;
  }
  litFreq[256]++;
}

// Run-length encode a code-length sequence with the 16/17/18 repeat codes.
// Each entry is [symbol, extra value, extra bits].
function runLengths(lens) {
  const out = [];
  let i = 0;
  const n = lens.length;
  while (i < n) {
    const v = lens[i];
    if (v === 0) {
      let run = 0;
      while (i + run < n && lens[i + run] === 0) run++;
      let left = run;
      while (left >= 11) {
        const take = left > 138 ? 138 : left;
        out.push([18, take - 11, 7]);
        left -= take;
      }
      if (left >= 3) {
        out.push([17, left - 3, 3]);
        left = 0;
      }
      while (left > 0) {
        out.push([0, 0, 0]);
        left--;
      }
      i += run;
    } else {
      out.push([v, 0, 0]);
      let run = 1;
      while (i + run < n && lens[i + run] === v) run++;
      let rest = run - 1;
      while (rest >= 3) {
        const take = rest > 6 ? 6 : rest;
        out.push([16, take - 3, 2]);
        rest -= take;
      }
      while (rest > 0) {
        out.push([v, 0, 0]);
        rest--;
      }
      i += run;
    }
  }
  return out;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// Write one deflate block for `tokens`: a dynamic Huffman block, unless a
// fixed Huffman block is smaller. `last` marks the final block.
function emitBlock(bits, tokens, litLen, distLen, last) {
  const { sym, dst, len, count } = tokens;
  let fixedBits = 3 + FIXED_LIT_LEN[256];
  for (let k = 0; k < count; k++) {
    fixedBits += FIXED_LIT_LEN[sym[k]];
    if (len[k] !== 0) fixedBits += LEN_EBITS[len[k]] + 5 + DIST_EBITS[dst[k]];
  }

  let hlit = 257;
  for (let i = 287; i >= 257; i--) {
    if (litLen[i]) {
      hlit = i + 1;
      break;
    }
  }
  let hdist = 1;
  for (let i = 29; i >= 0; i--) {
    if (distLen[i]) {
      hdist = i + 1;
      break;
    }
  }
  const both = new Uint8Array(hlit + hdist);
  both.set(litLen.subarray(0, hlit), 0);
  both.set(distLen.subarray(0, hdist), hlit);
  const rle = runLengths(both);
  const clFreq = new Uint32Array(19);
  for (const e of rle) clFreq[e[0]]++;
  padAlphabet(clFreq);
  const clLen = cappedLengths(clFreq, 7);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) {
    if (clLen[CL_ORDER[k]]) {
      hclen = k + 1;
      break;
    }
  }
  const clCodes = canonical(clLen).codes;
  let dynBits = 3 + 5 + 5 + 4 + hclen * 3 + litLen[256];
  for (const e of rle) dynBits += clLen[e[0]] + e[2];
  for (let k = 0; k < count; k++) {
    dynBits += litLen[sym[k]];
    if (len[k] !== 0) dynBits += LEN_EBITS[len[k]] + distLen[DIST_SYM[dst[k]]] + DIST_EBITS[dst[k]];
  }

  if (fixedBits <= dynBits) {
    bits.put(last ? 1 : 0, 1);
    bits.put(1, 2);
    for (let k = 0; k < count; k++) {
      bits.putCode(FIXED_LIT_CODES[sym[k]], FIXED_LIT_LEN[sym[k]]);
      if (len[k] !== 0) {
        bits.put(LEN_EVAL[len[k]], LEN_EBITS[len[k]]);
        bits.put(DIST_SYM[dst[k]], 5);
        bits.put(DIST_EVAL[dst[k]], DIST_EBITS[dst[k]]);
      }
    }
    bits.putCode(FIXED_LIT_CODES[256], FIXED_LIT_LEN[256]);
    return;
  }

  const litCodes = canonical(litLen).codes;
  const distCodes = canonical(distLen).codes;
  bits.put(last ? 1 : 0, 1);
  bits.put(2, 2);
  bits.put(hlit - 257, 5);
  bits.put(hdist - 1, 5);
  bits.put(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bits.put(clLen[CL_ORDER[k]], 3);
  for (const e of rle) {
    bits.putCode(clCodes[e[0]], clLen[e[0]]);
    if (e[2]) bits.put(e[1], e[2]);
  }
  for (let k = 0; k < count; k++) {
    bits.putCode(litCodes[sym[k]], litLen[sym[k]]);
    if (len[k] !== 0) {
      bits.put(LEN_EVAL[len[k]], LEN_EBITS[len[k]]);
      const ds = DIST_SYM[dst[k]];
      bits.putCode(distCodes[ds], distLen[ds]);
      bits.put(DIST_EVAL[dst[k]], DIST_EBITS[dst[k]]);
    }
  }
  bits.putCode(litCodes[256], litLen[256]);
}

// A whole zlib stream of `data`: two optimal-parsing passes per 256 KiB
// block (first priced by the fixed Huffman code, then by the code the
// first pass's tokens imply), each block written with fresh dynamic
// Huffman codes.
function zopfliDeflate(data) {
  const bits = new BitSink(data.length + 64);
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  // The LZ77 hash chains span the whole stream, so matches reach back
  // across block boundaries; only the optimal-parsing tables reset per
  // block.
  const head = new Int32Array(32768).fill(-1);
  const chain = new Int32Array(data.length);
  // Snapshots of the chain state at a block's start: the first parse of a
  // block inserts the block's positions, so the second parse must start
  // from the same chains (otherwise it could "match" positions ahead of
  // itself, which deflate cannot reference).
  const headSave = new Int32Array(32768);
  const chainSave = new Int32Array(BLOCK_BYTES);
  let pos = 0;
  while (pos < data.length) {
    const end = Math.min(data.length, pos + BLOCK_BYTES);
    const last = end === data.length;
    headSave.set(head);
    chainSave.set(chain.subarray(pos, end));
    const first = optimalParse(data, pos, end, FIXED_LIT_LEN, FIXED_DIST_LEN, head, chain);
    tallyTokens(first, litFreq, distFreq);
    padAlphabet(litFreq);
    padAlphabet(distFreq);
    const litLen1 = cappedLengths(litFreq, 15);
    const distLen1 = cappedLengths(distFreq, 15);
    head.set(headSave);
    chain.set(chainSave.subarray(0, end - pos), pos);
    const second = optimalParse(data, pos, end, litLen1, distLen1, head, chain);
    tallyTokens(second, litFreq, distFreq);
    padAlphabet(litFreq);
    padAlphabet(distFreq);
    const litLen2 = cappedLengths(litFreq, 15);
    const distLen2 = cappedLengths(distFreq, 15);
    emitBlock(bits, second, litLen2, distLen2, last);
    pos = end;
  }
  const deflated = bits.bytes();
  const out = new Uint8Array(2 + deflated.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(deflated, 2);
  const ad = adlerOf(data);
  out[2 + deflated.length] = (ad >>> 24) & 0xff;
  out[3 + deflated.length] = (ad >>> 16) & 0xff;
  out[4 + deflated.length] = (ad >>> 8) & 0xff;
  out[5 + deflated.length] = ad & 0xff;
  return out;
}

// ---------------------------------------------------------------------------
// PNG: decoding, filtering, writing
// ---------------------------------------------------------------------------

function assemblePng(chunks) {
  let size = PNG_MAGIC.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(PNG_MAGIC, 0);
  let at = PNG_MAGIC.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(tagBytes(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crcOf(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function headerChunk(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paethPredict(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Filter one row of `cur` against the row above (`prev`, null for the
// first row) with filter `type`, writing into `out`.
function filterOneRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paethPredict(a, b, c);
    }
  }
}

// Sum of the absolute values of a filtered row's bytes, treating each byte
// as signed: the classic "minimum sum of absolute differences" heuristic.
function absSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Decode a stored PNG (bit depth 8, not interlaced, colour types 0/2/3/4/6,
// only IHDR/PLTE/tRNS/IDAT/IEND chunks) to an RGBA raster. Returns
// { ok: true, width, height, rgba } or { ok: false, why }.
function readPng(bytes) {
  if (!(bytes instanceof Uint8Array)) return { ok: false, why: 'it is not bytes' };
  if (bytes.length < PNG_MAGIC.length || PNG_MAGIC.some((b, i) => bytes[i] !== b)) {
    return { ok: false, why: 'it does not start with the PNG signature' };
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = PNG_MAGIC.length;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let idatClosed = false;
  let ended = false;
  while (at < bytes.length) {
    if (ended) return { ok: false, why: 'it holds bytes after IEND' };
    if (at + 12 > bytes.length) return { ok: false, why: 'a chunk is cut short' };
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return { ok: false, why: 'a chunk claims bytes the file does not hold' };
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!/^[A-Za-z]{4}$/.test(type)) return { ok: false, why: 'a chunk has no chunk type' };
    if (crcOf(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return { ok: false, why: `the ${type} chunk fails its CRC` };
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (!['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND'].includes(type)) return { ok: false, why: `it holds a ${type} chunk` };
    if (header === null && type !== 'IHDR') return { ok: false, why: 'its first chunk is not IHDR' };
    if (type !== 'IDAT' && idat.length > 0) idatClosed = true;
    if (type === 'IHDR') {
      if (header !== null) return { ok: false, why: 'it holds IHDR twice' };
      if (len !== 13) return { ok: false, why: 'its IHDR is not 13 bytes' };
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], compression: data[10], filter: data[11], interlace: data[12] };
      if (header.width === 0 || header.height === 0) return { ok: false, why: 'its width or height is 0' };
      if (header.depth !== 8) return { ok: false, why: `its bit depth is ${header.depth}, not 8` };
      if (!Object.hasOwn(BYTES_PER_PIXEL, header.colourType)) return { ok: false, why: `its colour type is ${header.colourType}` };
      if (header.compression !== 0 || header.filter !== 0) return { ok: false, why: 'its compression or filter method is not 0' };
      if (header.interlace !== 0) return { ok: false, why: 'it is interlaced' };
    } else if (type === 'PLTE') {
      if (palette !== null) return { ok: false, why: 'it holds PLTE twice' };
      if (header.colourType !== 3) return { ok: false, why: 'it holds PLTE with another colour type' };
      if (idat.length > 0) return { ok: false, why: 'its PLTE follows IDAT' };
      if (len === 0 || len % 3 !== 0 || len > 768) return { ok: false, why: 'its PLTE is not 1 to 256 entries' };
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null) return { ok: false, why: 'it holds tRNS twice' };
      if (idat.length > 0) return { ok: false, why: 'its tRNS follows IDAT' };
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null) return { ok: false, why: 'its tRNS comes before PLTE' };
        if (len > palette.length / 3) return { ok: false, why: 'its tRNS holds more entries than its palette' };
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return { ok: false, why: 'its tRNS has the wrong length' };
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) return { ok: false, why: 'its tRNS names a sample over 255' };
      } else return { ok: false, why: `it holds tRNS with colour type ${ct}` };
      trns = data;
    } else if (type === 'IDAT') {
      if (idatClosed) return { ok: false, why: 'its IDAT chunks are not in a row' };
      if (header.colourType === 3 && palette === null) return { ok: false, why: 'its IDAT comes before PLTE' };
      idat.push(data);
    } else {
      if (len !== 0) return { ok: false, why: 'its IEND is not empty' };
      ended = true;
    }
  }
  if (!ended) return { ok: false, why: 'it has no IEND' };
  if (idat.length === 0) return { ok: false, why: 'it has no IDAT' };
  const { width, height, colourType } = header;
  const bpp = BYTES_PER_PIXEL[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  } catch (err) {
    return { ok: false, why: `its IDAT data is not one whole zlib stream (${String(err && err.message).split('\n')[0]})` };
  }
  if (raw.length !== expected) return { ok: false, why: `its IDAT data inflates to ${raw.length} bytes, not ${expected}` };
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return { ok: false, why: `row ${y} has filter type ${ft}` };
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paethPredict(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return { ok: false, why: `pixel ${i} names palette entry ${e} of ${entries}` };
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, rgba };
}

function writePng(width, height, form, idat) {
  const chunks = [['IHDR', headerChunk(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return assemblePng(chunks);
}

// ---------------------------------------------------------------------------
// Lossless forms: palette / grey / RGB / RGBA / tRNS key, and filter choice
// ---------------------------------------------------------------------------

function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}

// Survey a raster: is every pixel opaque, is every pixel grey, and —
// when there are at most 256 distinct colours — the colour list with
// counts, in first-appearance order.
function survey(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function keyColour(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The sample plane of `rgba` under colour type `ct` (6 returns the raster
// itself; 0/4/2 drop the channels the type does not carry).
function planeOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// Order palette entries: transparent entries first (by rising alpha),
// then opaque ones by luminance ('luminance') or by falling pixel count
// ('count'). Ties fall back to the raw colour word, so the order is fixed.
function orderPalette(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteData(rgba, colours, order) {
  const entries = orderPalette(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

const PALETTE_FILTERS = [0];
const PALETTE_LUM_FILTERS = [0, 'minsum', 'brute1'];
const CHANNEL_FILTERS = [0, 1, 2, 3, 4, 'minsum', 'pairs', 'brute1'];

// Every lossless form a raster can take, each with the filter plans worth
// trying for it. Palette forms come first; when the picture is grey the
// grey form is auditioned too, and when it is not grey the palette forms
// are the whole list.
function candidateForms(rgba) {
  const { opaque, grey, colours } = survey(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', PALETTE_FILTERS], ['luminance', PALETTE_LUM_FILTERS]]) {
      const p = paletteData(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : keyColour(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: planeOf(rgba, ct), plte: null, trns, filters: CHANNEL_FILTERS });
  return forms;
}

const extraChunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// How many distinct byte pairs a filtered row holds, tracked with a
// stamp array so no clearing pass is needed.
function distinctPairs(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// The raw data of an image of `samples` (height rows of width x bpp
// samples), each row behind its filter byte, by `choice`: a filter type
// (0 to 4) for every row, or 'minsum' (least signed-sum), 'pairs'
// (fewest distinct byte pairs), or 'brute1' (each row's five filters
// weighed by a real zlib level 1 run over the 32 KiB written before it,
// the smallest kept).
function filteredData(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterOneRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    let best = Infinity;
    if (choice === 'brute1') {
      const before = raw.subarray(Math.max(0, at - 32768), at);
      for (let t = 0; t < 5; t++) {
        filterOneRow(t, cur, prev, bpp, trial[t].subarray(1));
        const cost = deflateSync(trial[t], before.length === 0 ? { level: 1, memLevel: 8 } : { level: 1, memLevel: 8, dictionary: before }).length;
        if (cost < best) {
          best = cost;
          type = t;
        }
      }
    } else {
      for (let t = 0; t < 5; t++) {
        filterOneRow(t, cur, prev, bpp, trial[t].subarray(1));
        let cost;
        if (choice === 'minsum') cost = absSum(trial[t].subarray(1));
        else cost = distinctPairs(trial[t].subarray(1), seen, ++stamp);
        if (cost < best) {
          best = cost;
          type = t;
        }
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

const SCREEN = { level: 6, memLevel: 8 };
const BEST_ZLIB = { level: 9, memLevel: 9 };

// Squeeze one picture: screen every lossless form and filter plan with
// zlib level 6, then re-encode the winner with the optimal parser (keeping
// zlib level 9 whenever it is smaller).
function squeeze(rgba, width, height) {
  let best = null;
  for (const form of candidateForms(rgba)) {
    for (const choice of form.filters) {
      const data = filteredData(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(data, SCREEN);
      const bytes = z.length + extraChunkBytes(form);
      if (best === null || bytes < best.bytes) best = { form, data, bytes };
    }
  }
  const mine = zopfliDeflate(best.data);
  const z9 = deflateSync(best.data, BEST_ZLIB);
  const idat = mine.length <= z9.length ? mine : z9;
  return writePng(width, height, best.form, idat);
}

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(IN_DIR).sort()) {
  const image = readPng(new Uint8Array(readFileSync(join(IN_DIR, id, 'image.png'))));
  if (!image.ok) throw new Error(`${id}/image.png: ${image.why}`);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'image.png'), squeeze(image.rgba, image.width, image.height));
}

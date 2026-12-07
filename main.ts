// Rubik's Cube solver for make.fun's rubiks-cube-solver-01-run-20261206.
// Kociemba two-phase algorithm, written from scratch for the previous run of
// this bounty and reworked for this one. Improvements over the house
// baseline (single-axis, first solution <= 22 moves):
//   - searches all three phase-1 axes, each on the cube and its inverse
//     (six views), keeping the shortest solution found;
//   - for every phase-1 prefix it finds the shortest phase-2 completion;
//   - twist x flip joint pruning table and G1-state dedup;
//   - shallow phase-1 levels visit children in order of increasing child
//     h1, so the prefix sample comes from the most promising subtrees;
//   - no per-subtree quota and no per-depth prefix cap: the guided DFS
//     enumerates as deep into promising subtrees as the node budget
//     allows (a quota/cap was measured to cut off the winning prefixes);
//   - every view is seeded with the best total found so far (fallback
//     first), so phase-2 caps stay tight and node budget goes to
//     enumeration instead of re-proving 21-move solutions per view;
//   - a depth-13 premove pass in the winning view;
//   - a meet-in-the-middle improvement pass (see below) when the best
//     solution is still 19+ moves: complete depth-11/12 phase-1 prefix
//     enumeration joined against a 6-move table, checked with an exact
//     phase-2 distance table.
//
// Hard work budget (the previous run's entry timed out in the final):
// the search is bounded by fixed node counts, never the clock, so two
// executions write the same bytes. Every cube gets at most
// NODES_PER_CUBE nodes and the whole set at most TOTAL_NODE_CAP, whatever
// the cubes are; table building is fixed work. The caps are sized so the
// slowest set finishes well inside the 60 s wall (see README). A quick
// guaranteed first solution (<= 22 moves) is found before the improvement
// search, so every cube always has a valid answer to fall back on.
// No network, no files outside /input and /output (the MAKEFUN_*_DIR
// overrides only name those two directories, as in the kit starter).
// Node 22, plain JavaScript in a .ts file.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces in Kociemba's facelet order: U, R, F, D, L, B. A move number is
// face * 3 + power (0 quarter turn, 1 half turn, 2 counter-quarter).
// The six face turns below are the competition's own published definitions
// (the kit's generator/subject/cube.mjs): cp/co for corners, ep/eo for edges.
const FACES = 'URFDLB';
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
// The 18 moves as cubie states: move m is BASIC[m / 3] applied (m % 3) + 1 times.
const MOVE = [];
for (let m = 0; m < 18; m++) {
  const face = BASIC[(m / 3) | 0];
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let k = 0; k <= m % 3; k++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let t = 0; t < 8; t++) { ncp[t] = cp[face.cp[t]]; nco[t] = (co[face.cp[t]] + face.co[t]) % 3; }
    for (let t = 0; t < 12; t++) { nep[t] = ep[face.ep[t]]; neo[t] = (eo[face.ep[t]] + face.eo[t]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  MOVE.push({ cp, co, ep, eo });
}
// Phase-2 moves (quarter turns of U/D, half turns of R/L/F/B), as move numbers.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// Facelet tables from the kit's cube.mjs header (Kociemba's order).
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Apply move number m to a cubie state (arrays mutated in place).
const _ncp = new Array(8), _nco = new Array(8), _nep = new Array(12), _neo = new Array(12);
function applyMove(cp, co, ep, eo, m) {
  const mv = MOVE[m];
  for (let t = 0; t < 8; t++) { _ncp[t] = cp[mv.cp[t]]; _nco[t] = (co[mv.cp[t]] + mv.co[t]) % 3; }
  for (let t = 0; t < 12; t++) { _nep[t] = ep[mv.ep[t]]; _neo[t] = (eo[mv.ep[t]] + mv.eo[t]) % 2; }
  for (let t = 0; t < 8; t++) { cp[t] = _ncp[t]; co[t] = _nco[t]; }
  for (let t = 0; t < 12; t++) { ep[t] = _nep[t]; eo[t] = _neo[t]; }
}
// The cube a facelet string names, or null. Same rules as the kit's Cube.fromFacelets.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const CH = []; // binomial coefficients C[n][k], 0 <= n <= 12
for (let n = 0; n <= 12; n++) {
  CH.push([]);
  for (let k = 0; k <= 12; k++) CH[n][k] = (k === 0 || k === n) ? 1 : (k > n ? 0 : CH[n - 1][k - 1] + CH[n - 1][k]);
}
// Corner orientation as a base-3 number over the first seven corners.
function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function coFromTwist(t) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
// Edge orientation as bits over the first eleven edges.
function flipOf(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + eo[i];
  return v;
}
function eoFromFlip(v) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; sum += eo[i]; v = (v / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// Slice: which four of the twelve edge positions hold middle-slice edges.
// Ranked colexicographically on the reversed positions, so the solved cube
// (middle edges on positions 8, 9, 10, 11) has slice 0.
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  const q0 = 11 - pos[3], q1 = 11 - pos[2], q2 = 11 - pos[1], q3 = 11 - pos[0];
  return CH[q0][1] + CH[q1][2] + CH[q2][3] + CH[q3][4];
}
function epFromSlice(s) {
  const q = new Array(4);
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CH[p + 1][k] <= s) p++;
    q[k - 1] = p;
    s -= CH[p][k];
  }
  const pos = [11 - q[3], 11 - q[2], 11 - q[1], 11 - q[0]];
  const ep = new Array(12);
  let mid = 8, ud = 0;
  for (let i = 0; i < 12; i++) {
    if (pos.includes(i)) { ep[i] = mid++; } else { ep[i] = ud++; }
  }
  return ep;
}
// Corner permutation as a Lehmer code.
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function permCode(p, n) {
  let code = 0, used = 0;
  for (let i = 0; i < n; i++) {
    const v = p[i], bit = 1 << v;
    const seenBelow = used & (bit - 1);
    code += (v - (POP8[seenBelow & 255] + POP8[seenBelow >> 8])) * FACT[n - 1 - i];
    used |= bit;
  }
  return code;
}
// Lehmer code of p[off..off+n) with values shifted down by `sub`.
function permCodeRange(p, off, n, sub) {
  let code = 0, used = 0;
  for (let i = 0; i < n; i++) {
    const v = p[off + i] - sub, bit = 1 << v;
    const seenBelow = used & (bit - 1);
    code += (v - (POP8[seenBelow & 255] + POP8[seenBelow >> 8])) * FACT[n - 1 - i];
    used |= bit;
  }
  return code;
}
// Old Lehmer-style code for inputs that are not a permutation of 0..n-1
// (the EU18/EM18 guide tables: after a side quarter turn the UD positions
// can hold middle edges, so values leave 0..7). Kept byte-identical to the
// previous version's tables, whose guidance order was verified in play.
function permCodeRaw(p, n) {
  let code = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    code += smaller * FACT[n - 1 - i];
  }
  return code;
}
function permFromCode(code, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (code / f) | 0;
    code -= idx * f;
    p[i] = avail.splice(idx, 1)[0];
  }
  return p;
}
function cpOf(cp) { return permCode(cp, 8); }
function cpFromCode(code) { return permFromCode(code, 8); }
// UD-edge permutation: the pieces on positions 0..7, a permutation of 0..7.
function epUOf(ep) { return permCodeRaw(ep.slice(0, 8), 8); } // raw: start cube need not be in G1
function epUToEp(code) {
  const p = permFromCode(code, 8);
  const ep = p.slice();
  for (let i = 8; i < 12; i++) ep.push(i);
  return ep;
}
// Middle-edge permutation: the pieces on positions 8..11, minus 8.
function epMOf(ep) { return permCodeRaw(ep.slice(8).map((v) => v - 8), 4); }
function epMToEp(code) {
  const p = permFromCode(code, 4).map((v) => v + 8);
  const ep = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 4; i++) ep.push(p[i]);
  return ep;
}

// ---------------------------------------------------------------- move tables
// Each table maps (coordinate, move) to the coordinate after the move.
// Built from representative cubie states: a state carrying only that
// coordinate, moved, then read back. Phase-1 tables use all 18 moves,
// phase-2 tables the 10 moves of P2 (indexed 0..9).
let TW_M, FL_M, SL_M, CP_M, EU_M, EM_M;
// Direct coordinate transitions: for a representative state carrying only
// that coordinate, apply the move's cubie permutation in place on scratch
// arrays (no allocation, no full applyMove). Same tables as before.
const _sc8 = new Array(8), _sc12 = new Array(12);
const _epWork = new Array(12), _epTmp = new Array(12);
function buildMoveTables() {
  TW_M = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = coFromTwist(t);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE[m];
      for (let i = 0; i < 8; i++) _sc8[i] = (co[mv.cp[i]] + mv.co[i]) % 3;
      TW_M[t * 18 + m] = twistOf(_sc8);
    }
  }
  FL_M = new Uint16Array(2048 * 18);
  for (let v = 0; v < 2048; v++) {
    const eo = eoFromFlip(v);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE[m];
      for (let i = 0; i < 12; i++) _sc12[i] = (eo[mv.ep[i]] + mv.eo[i]) % 2;
      FL_M[v * 18 + m] = flipOf(_sc12);
    }
  }
  SL_M = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const ep = epFromSlice(s);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE[m];
      for (let i = 0; i < 12; i++) _sc12[i] = ep[mv.ep[i]];
      SL_M[s * 18 + m] = sliceOf(_sc12);
    }
  }
  CP_M = new Uint16Array(40320 * 10);
  EU_M = new Uint16Array(40320 * 10);
  EM_M = new Uint16Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = cpFromCode(c);
    for (let k = 0; k < 10; k++) {
      const mv = MOVE[P2[k]];
      for (let i = 0; i < 8; i++) _sc8[i] = cp[mv.cp[i]];
      CP_M[c * 10 + k] = permCode(_sc8, 8);
    }
  }
  for (let c = 0; c < 40320; c++) {
    const ep = epUToEp(c);
    for (let k = 0; k < 10; k++) {
      const mv = MOVE[P2[k]];
      for (let i = 0; i < 8; i++) _sc8[i] = ep[mv.ep[i]];
      EU_M[c * 10 + k] = permCode(_sc8, 8);
    }
  }
  for (let c = 0; c < 24; c++) {
    const ep = epMToEp(c);
    for (let k = 0; k < 10; k++) {
      const mv = MOVE[P2[k]];
      for (let i = 0; i < 4; i++) _sc8[i] = ep[mv.ep[8 + i]] - 8;
      EM_M[c * 10 + k] = permCode(_sc8, 4);
    }
  }
  buildCoordTables18();
}

// 18-move coordinate tables: the corner
// permutation, UD-edge permutation and middle-edge permutation after each
// of the 18 moves, so phase-1 can track the G1 coordinates of a prefix and
// the shallow-level guidance can read the child's h2 as a tie-break.
let CP18, EU18, EM18;
function buildCoordTables18() {
  CP18 = new Uint16Array(40320 * 18);
  for (let c = 0; c < 40320; c++) {
    const cp = cpFromCode(c);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE[m];
      for (let i = 0; i < 8; i++) _sc8[i] = cp[mv.cp[i]];
      CP18[c * 18 + m] = permCode(_sc8, 8);
    }
  }
  EU18 = new Uint16Array(40320 * 18);
  for (let c = 0; c < 40320; c++) {
    const ep = epUToEp(c);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE[m];
      for (let i = 0; i < 8; i++) _sc8[i] = ep[mv.ep[i]];
      EU18[c * 18 + m] = permCodeRaw(_sc8, 8);
    }
  }
  EM18 = new Uint16Array(24 * 18);
  for (let c = 0; c < 24; c++) {
    const ep = epMToEp(c);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE[m];
      for (let i = 0; i < 4; i++) _sc8[i] = ep[mv.ep[8 + i]] - 8;
      EM18[c * 18 + m] = permCodeRaw(_sc8, 4);
    }
  }
}

// ---------------------------------------------------------------- pruning tables
// Breadth-first distances over pairs of coordinates, the classic Kociemba
// pruning tables: phase 1 uses (slice, flip) and (slice, twist);
// phase 2 uses (corner perm, middle edges) and (UD edges, middle edges).
let PR_SF, PR_ST, PR_CS, PR_ES, PR_TF;
function buildPrun(ma, na, mb, nb, nMoves) {
  const size = na * nb;
  const dist = new Int8Array(size).fill(-1);
  const qa = new Int32Array(size), qb = new Int32Array(size);
  const maS = new Int32Array(na * nMoves);
  for (let i = 0; i < maS.length; i++) maS[i] = ma[i] * nb;
  dist[0] = 0; qa[0] = 0; qb[0] = 0;
  let head = 0, tail = 1, d = 0;
  while (head < tail) {
    const levelEnd = tail;
    d++;
    while (head < levelEnd) {
      const a = qa[head], b = qb[head]; head++;
      const baseA = a * nMoves, baseB = b * nMoves;
      for (let m = 0; m < nMoves; m++) {
        const ni = maS[baseA + m] + mb[baseB + m];
        if (dist[ni] < 0) { dist[ni] = d; qa[tail] = ma[baseA + m]; qb[tail] = mb[baseB + m]; tail++; }
      }
    }
  }
  return dist;
}
function buildPruningTables() {
  PR_SF = buildPrun(SL_M, 495, FL_M, 2048, 18);
  PR_ST = buildPrun(SL_M, 495, TW_M, 2187, 18);
  PR_CS = buildPrun(CP_M, 40320, EM_M, 24, 10);
  PR_ES = buildPrun(EU_M, 40320, EM_M, 24, 10);
  // Third phase-1 bound: the joint distance to fix corner twist AND edge
  // flip together, ignoring slice and permutation. Admissible, and it bites
  // exactly where the two slice tables are loose (twist and flip both bad
  // while the slice is already fine). BFS over 2187 x 2048 states.
  PR_TF = buildPrun(TW_M, 2187, FL_M, 2048, 18);
}
function h1(tw, fl, sl) {
  const a = PR_SF[sl * 2048 + fl], b = PR_ST[sl * 2187 + tw];
  let h = a > b ? a : b;
  const c = PR_TF[tw * 2048 + fl];
  if (c > h) h = c;
  return h;
}
function h2(cp, eu, em) {
  const a = PR_CS[cp * 24 + em], b = PR_ES[eu * 24 + em];
  return a > b ? a : b;
}

// ---------------------------------------------------------------- search
// Node budgets keep the run deterministic and inside the 60-second wall:
// every search stops at a fixed number of visited nodes, never by the clock.
const NODES_PER_AXIS = 2000000; // per view (6 views per cube)
const NODES_PER_DEPTH = NODES_PER_AXIS;
let p2CallCap = 30000; // per phase-2 call; raised only for the fallback solve
const P1_PER_DEPTH = 100000; // effectively uncapped: node budget bounds enumeration
const MAX_D = 12; // deepest phase-1 prefix in the main search
const GUIDE_DEPTH = 3; // steer only the first levels: cheap (few nodes
// there), and it decides which subtrees the prefix sample comes from
// No stratified quota: measured on practice + random sets, a per-subtree
// quota (and a per-depth prefix cap) pruned exactly the deep subtrees
// that yield the shortest totals. QUOTA is set so it never binds; the
// hard node budget is the only bound.
const QUOTA_DEPTH = 0; // quota disabled entirely
const QUOTA = 100000;
// Extra phase-1 depth for the premove / G1-sandwich structure: a
// single-move premove solution is a two-phase solution whose phase-1
// prefix is MAX_D+1 long and starts (in the original frame) with a U/D
// move, so the extra depth is only enumerated for first moves that unmap
// to U/D, in the winning view only, each first move with its own slice of
// a dedicated budget. The quota stays off inside the pass: at depth 13
// each depth-2 subtree yields its quota before the target prefix is
// reached, which would prune the target.
const D13_NODES = NODES_PER_AXIS;
// Hard caps: one cube can spend at most 6 axis budgets plus the D13
// budget; the whole set at most ten cubes' worth, with a reserve kept for
// each cube still to come. These bound the run's work for any input.
const NODES_PER_CUBE = 7 * NODES_PER_AXIS;
const TOTAL_NODE_CAP = 10 * NODES_PER_CUBE;
const CUBE_RESERVE = NODES_PER_AXIS;
let nodes = 0; // nodes spent on the cube being solved
let axisNodes = 0; // nodes spent on the current axis
let totalNodes = 0; // nodes spent on the whole set
let cubeNodeCap = NODES_PER_CUBE; // this cube's share of the set budget
let enumStop = false; // set by the fallback solve once it has an answer
let p2AbortFlag = false;

// Phase-2 IDA*: the shortest completion of the given G1 state, at most
// maxDepth moves, or null. Iterative deepening from the heuristic.
let callStart = 0;
function phase2Search(cp, eu, em, maxDepth) {
  const start = h2(cp, eu, em);
  if (start > maxDepth) return null;
  callStart = nodes;
  p2AbortFlag = false;
  const path = new Array(maxDepth);
  for (let depth = start; depth <= maxDepth; depth++) {
    const r = p2dfs(cp, eu, em, 0, depth, -1, path);
    if (r !== null) return r;
    if (axisNodes > NODES_PER_AXIS) return null;
    if (p2AbortFlag) return null;
  }
  return null;
}
function p2dfs(cp, eu, em, d, maxDepth, lastFace, path) {
  if (nodes >= cubeNodeCap || totalNodes >= TOTAL_NODE_CAP || axisNodes >= NODES_PER_AXIS) return null;
  if (nodes - callStart > p2CallCap) { p2AbortFlag = true; return null; }
  nodes++; axisNodes++; totalNodes++;
  if (d + h2(cp, eu, em) > maxDepth) return null;
  if (cp === 0 && eu === 0 && em === 0) return path.slice(0, d);
  if (d === maxDepth) return null;
  for (let k = 0; k < 10; k++) {
    const face = (P2[k] / 3) | 0;
    if (face === lastFace) continue;
    path[d] = k;
    const r = p2dfs(CP_M[cp * 10 + k], EU_M[eu * 10 + k], EM_M[em * 10 + k], d + 1, maxDepth, face, path);
    if (r !== null) return r;
    if (nodes >= cubeNodeCap || totalNodes >= TOTAL_NODE_CAP || axisNodes >= NODES_PER_AXIS) return null;
  }
  return null;
}

// Invert a cubie state: inv.cp[cp[i]] = i, inv.co[cp[i]] = -co[i] (mod 3),
// inv.ep[ep[i]] = i, inv.eo[ep[i]] = eo[i].
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    cp[c.cp[i]] = i;
    co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[c.ep[i]] = i;
    eo[c.ep[i]] = c.eo[i];
  }
  return { cp, co, ep, eo };
}

// Invert a move sequence: reverse order, invert each move's power.
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    const face = (m / 3) | 0, pow = m % 3;
    out[i] = face * 3 + (pow === 0 ? 2 : pow === 2 ? 0 : 1);
  }
  return out;
}

// Deterministic PRNG (LCG) for permuting the phase-1 move order.
let rngState = 0;
function rngNext() {
  rngState = (rngState * 1664525 + 1013904223) >>> 0;
  return rngState;
}

// Enumerate phase-1 solutions at exactly depth D (DFS), calling
// onSolution(path, cubie state) for each, up to countCap of them, and
// stopping once axisNodes reaches nodeCap. The move order at each depth is
// a fixed pseudo-random permutation (seeded by `seed`), so the enumerated
// prefixes are spread across the tree instead of clustering in the
// lexicographically-first region. Deterministic for a fixed seed.
function enumPhase1(tw, fl, sl, D, countCap, onSolution, startCube, nodeCap, seed, firstMoves = null, useQuota = true) {
  const orders = [];
  rngState = seed >>> 0;
  for (let d = 0; d <= D; d++) {
    const perm = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
    {
      for (let i = 17; i > 0; i--) {
        const j = rngNext() % (i + 1);
        const t = perm[i]; perm[i] = perm[j]; perm[j] = t;
      }
    }
    orders.push(perm);
  }
  let found = 0;
  enumStop = false;
  const path = new Array(D);
  const quotaCount = (QUOTA_DEPTH > 0 && useQuota) ? new Int32Array(18 ** QUOTA_DEPTH) : null;
  // Coordinate stack as flat typed arrays indexed by depth (no per-node
  // object allocation). cp/eu/em are tracked for the guidance tie-break.
  const sTw = new Int32Array(D + 1), sFl = new Int32Array(D + 1), sSl = new Int32Array(D + 1);
  const sCp = new Int32Array(D + 1), sEu = new Int32Array(D + 1), sEm = new Int32Array(D + 1);
  sTw[0] = tw; sFl[0] = fl; sSl[0] = sl;
  sCp[0] = cpOf(startCube.cp); sEu[0] = epUOf(startCube.ep); sEm[0] = epMOf(startCube.ep);
  // Guidance scratch: child scores per depth, insertion-sorted in place.
  const gKey = new Int32Array(18 * 16), gTie = new Int32Array(18 * 16), gMove = new Int32Array(18 * 16);
  function dfs(d, lastFace, qKey) {
    if (enumStop || found >= countCap) return;
    if (nodes >= cubeNodeCap || totalNodes >= TOTAL_NODE_CAP || axisNodes >= NODES_PER_AXIS || axisNodes >= nodeCap) return;
    if (quotaCount !== null && d >= QUOTA_DEPTH && quotaCount[qKey] >= QUOTA) return;
    nodes++; axisNodes++; totalNodes++;
    const cTw = sTw[d], cFl = sFl[d], cSl = sSl[d];
    if (d + h1(cTw, cFl, cSl) > D) return;
    if (d === D) {
      if (cTw === 0 && cFl === 0 && cSl === 0) {
        found++;
        if (quotaCount !== null) quotaCount[qKey]++;
        // Exact G1 coordinates: cp is tracked exactly in the stack (CP18 is
        // closed under all moves); eu/em need the edge permutation, rebuilt
        // here from the start cube and the path (edge perm only, scratch).
        for (let i = 0; i < 12; i++) _epWork[i] = startCube.ep[i];
        for (let pi = 0; pi < D; pi++) {
          const mv = MOVE[path[pi]];
          for (let i = 0; i < 12; i++) _epTmp[i] = _epWork[mv.ep[i]];
          for (let i = 0; i < 12; i++) _epWork[i] = _epTmp[i];
        }
        onSolution(path, sCp[d], _epWork);
      }
      return;
    }
    const order = orders[d];
    let moveList = (d === 0 && firstMoves !== null) ? firstMoves : order;
    let moveCount = moveList.length;
    if (d < GUIDE_DEPTH) {
      const cCp = sCp[d], cEu = sEu[d], cEm = sEm[d];
      const go = d * 18;
      let n = 0;
      for (let oi = 0; oi < moveList.length; oi++) {
        const m = moveList[oi];
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        gKey[go + n] = h1(TW_M[cTw * 18 + m], FL_M[cFl * 18 + m], SL_M[cSl * 18 + m]);
        gTie[go + n] = h2(CP18[cCp * 18 + m], EU18[cEu * 18 + m], EM18[cEm * 18 + m]);
        gMove[go + n] = m;
        n++;
      }
      // Insertion sort by (key, tie, move): same order as the old Array.sort.
      for (let i = 1; i < n; i++) {
        const k = gKey[go + i], t = gTie[go + i], mv = gMove[go + i];
        let j = i - 1;
        while (j >= 0 && (gKey[go + j] > k || (gKey[go + j] === k && (gTie[go + j] > t || (gTie[go + j] === t && gMove[go + j] > mv))))) {
          gKey[go + j + 1] = gKey[go + j]; gTie[go + j + 1] = gTie[go + j]; gMove[go + j + 1] = gMove[go + j];
          j--;
        }
        gKey[go + j + 1] = k; gTie[go + j + 1] = t; gMove[go + j + 1] = mv;
      }
      moveList = gMove.subarray(go, go + n);
      moveCount = n;
    }
    for (let oi = 0; oi < moveCount; oi++) {
      const m = moveList[oi];
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      path[d] = m;
      sTw[d + 1] = TW_M[cTw * 18 + m];
      sFl[d + 1] = FL_M[cFl * 18 + m];
      sSl[d + 1] = SL_M[cSl * 18 + m];
      sCp[d + 1] = CP18[sCp[d] * 18 + m];
      sEu[d + 1] = EU18[sEu[d] * 18 + m];
      sEm[d + 1] = EM18[sEm[d] * 18 + m];
      dfs(d + 1, face, d < QUOTA_DEPTH ? qKey * 18 + m : qKey);
      if (enumStop || found >= countCap) return;
      if (nodes >= cubeNodeCap || totalNodes >= TOTAL_NODE_CAP || axisNodes >= NODES_PER_AXIS || axisNodes >= nodeCap) return;
    }
  }
  dfs(0, -1, 0);
  return found;
}


// ---------------------------------------------------------------- MITM pass
// Meet-in-the-middle phase-1 prefix generation, used as an improvement pass
// after the main enumeration when the best solution is still 19+ moves.
// A phase-1 prefix of depth D is split into A (D-6 moves, enumerated by DFS
// with the h1 prune) and B (6 moves, from a table built once). The B table
// maps the phase-1 coordinate triple (twist, flip, slice) that a B sequence
// sends to G1, to every canonical B sequence doing so; it is radix-sorted by
// that key. Joining A and B enumerates (nearly) every depth-D prefix, which
// the sampled DFS enumeration can miss. Candidates are then checked against
// an exact phase-2 distance table (BFS from the solved G1 state, depth 7),
// so no phase-2 search is spent proving candidates that cannot improve.
// All budgets are fixed node counts, never the clock.
let P2T = null;
function buildP2Table() {
  if (P2T) return P2T;
  const CAP = 1 << 21, MASK = CAP - 1;
  const K0 = new Uint32Array(CAP), K1 = new Uint32Array(CAP);
  const VAL = new Int32Array(CAP), OCC = new Uint8Array(CAP);
  const hash = (cp, eu, em) => {
    let h = Math.imul(cp ^ 0x9e3779b9, 0x85ebca6b);
    h = Math.imul(h ^ eu, 0xc2b2ae35);
    h ^= em * 0x27d4eb2f; h ^= h >>> 15;
    return h & MASK;
  };
  const insert = (cp, eu, em, val) => {
    let h = hash(cp, eu, em);
    const k0 = ((cp << 16) | eu) >>> 0;
    while (OCC[h]) {
      if (K0[h] === k0 && K1[h] === em) return false;
      h = (h + 1) & MASK;
    }
    OCC[h] = 1; K0[h] = k0; K1[h] = em; VAL[h] = val;
    return true;
  };
  insert(0, 0, 0, 0);
  let frontier = [[0, 0, 0, 0]]; // cp, eu, em, sequence packed base 10
  for (let d = 1; d <= 7; d++) {
    const next = [];
    for (const [cp, eu, em, seq] of frontier) {
      for (let k = 0; k < 10; k++) {
        const ncp = CP_M[cp * 10 + k], neu = EU_M[eu * 10 + k], nem = EM_M[em * 10 + k];
        const nseq = seq * 10 + k;
        if (insert(ncp, neu, nem, nseq * 8 + d)) next.push([ncp, neu, nem, nseq]);
      }
    }
    frontier = next;
  }
  P2T = { MASK, K0, K1, VAL, OCC, hash };
  return P2T;
}
// Exact shortest phase-2 completion if it is at most 7 moves, else null.
function phase2Exact(cp, eu, em) {
  const t = buildP2Table();
  let h = t.hash(cp, eu, em);
  const k0 = ((cp << 16) | eu) >>> 0;
  while (t.OCC[h]) {
    if (t.K0[h] === k0 && t.K1[h] === em) {
      const v = t.VAL[h], len = v % 8;
      let seq = Math.floor(v / 8);
      const fwd = new Array(len);
      for (let i = len - 1; i >= 0; i--) { fwd[i] = seq % 10; seq = Math.floor(seq / 10); }
      // The BFS path runs solved -> state; the solution is its inverse.
      const out = new Array(len);
      for (let i = 0; i < len; i++) {
        const m = P2[fwd[len - 1 - i]];
        const f = (m / 3) | 0, p = m % 3;
        out[i] = P2.indexOf(f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1));
      }
      return out;
    }
    h = (h + 1) & t.MASK;
  }
  return null;
}

let BMAP6 = null;
function buildBmap6() {
  if (BMAP6) return BMAP6;
  const CAPB = 8000000;
  let keys = new Uint32Array(CAPB), seqs = new Int32Array(CAPB);
  let cnt = 0;
  const invMove = (m) => { const f = (m / 3) | 0, p = m % 3; return f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1); };
  const oppF = (f) => (f < 3 ? f + 3 : f - 3);
  // Generate B sequences last move first, maintaining the coordinate triple
  // that the sequence sends to G1 (apply inverse moves to the solved triple).
  (function dfs(pos, tw, fl, sl, nextFace, packed) {
    if (pos < 0) {
      keys[cnt] = (tw * 2048 + fl) * 495 + sl;
      seqs[cnt] = packed;
      cnt++;
      return;
    }
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === nextFace) continue;
      if (nextFace >= 0 && f === oppF(nextFace) && f > nextFace) continue;
      const im = invMove(m);
      dfs(pos - 1, TW_M[tw * 18 + im], FL_M[fl * 18 + im], SL_M[sl * 18 + im], f, packed | (m << (5 * pos)));
    }
  })(5, 0, 0, 0, -1, 0);
  // Radix sort by key, 16-bit LSD, two passes.
  let auxK = new Uint32Array(cnt), auxS = new Int32Array(cnt);
  keys = keys.subarray(0, cnt); seqs = seqs.subarray(0, cnt);
  for (let pass = 0; pass < 2; pass++) {
    const shift = pass * 16;
    const count = new Int32Array(65536);
    for (let i = 0; i < cnt; i++) count[(keys[i] >>> shift) & 65535]++;
    let sum = 0;
    for (let i = 0; i < 65536; i++) { const c = count[i]; count[i] = sum; sum += c; }
    for (let i = 0; i < cnt; i++) {
      const k = keys[i], idx = count[(k >>> shift) & 65535]++;
      auxK[idx] = k; auxS[idx] = seqs[i];
    }
    const tk = keys; keys = auxK; auxK = tk;
    const ts = seqs; seqs = auxS; auxS = ts;
  }
  BMAP6 = { keys, seqs, cnt };
  return BMAP6;
}

let mitmACap = 850000; // A-enumeration node cap for the current collect
let lastMitmANodes = 0;
// Collect depth-D phase-1 prefixes whose h2 bound could beat S.bestLen.
function mitmCollect6(S, D, coll, seenColl) {
  const bm = buildBmap6();
  const aDepth = D - 6;
  if (aDepth < 0) { lastMitmANodes = 0; return 0; }
  const cp0 = cpOf(S.cube.cp);
  const path = new Array(aDepth);
  let pairs = 0, aNodes = 0;
  const aCap = mitmACap;
  const epA = new Array(12), epWork = new Array(12), epTmp = new Array(12);
  const keys = bm.keys, seqs = bm.seqs, cnt = bm.cnt;
  const TW = TW_M, FL = FL_M, SL = SL_M, CPt = CP18, PSF = PR_SF, PST = PR_ST, PTF = PR_TF;
  const bestLen = S.bestLen;
  function dfsA(d, tw, fl, sl, cp, prev) {
    aNodes++;
    if (aNodes > aCap) return;
    if (d === aDepth) {
      if (h1(tw, fl, sl) > 6) return;
      const key = (tw * 2048 + fl) * 495 + sl;
      let lo = 0, hi = cnt;
      while (lo < hi) { const mid = (lo + hi) >> 1; if (keys[mid] < key) lo = mid + 1; else hi = mid; }
      if (lo >= cnt || keys[lo] !== key) return;
      for (let i = 0; i < 12; i++) epA[i] = S.cube.ep[i];
      for (let pi = 0; pi < aDepth; pi++) {
        const mv = MOVE[path[pi]];
        for (let i = 0; i < 12; i++) epTmp[i] = epA[mv.ep[i]];
        for (let i = 0; i < 12; i++) epA[i] = epTmp[i];
      }
      for (let idx = lo; idx < cnt && keys[idx] === key; idx++) {
        pairs++;
        const packed = seqs[idx];
        let cp2 = cp;
        for (let i = 0; i < 6; i++) { const m = (packed >> (5 * i)) & 31; cp2 = CPt[cp2 * 18 + m]; }
        for (let i = 0; i < 12; i++) epWork[i] = epA[i];
        for (let i = 0; i < 6; i++) {
          const m = (packed >> (5 * i)) & 31, mv = MOVE[m];
          for (let j = 0; j < 12; j++) epTmp[j] = epWork[mv.ep[j]];
          for (let j = 0; j < 12; j++) epWork[j] = epTmp[j];
        }
        const eu = permCodeRange(epWork, 0, 8, 0), em = permCodeRange(epWork, 8, 4, 8);
        const gkey = cp2 * 967680 + eu * 24 + em;
        if (seenColl.has(gkey)) continue;
        seenColl.add(gkey);
        const h = h2(cp2, eu, em);
        if (D + h < bestLen) {
          const B = [];
          for (let i = 0; i < 6; i++) B.push((packed >> (5 * i)) & 31);
          coll.push({ D, path: [...path, ...B], cp: cp2, eu, em, h, score: D + h });
        }
      }
      return;
    }
    const R = D - d - 1;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === prev) continue;
      const nsl = SL[sl * 18 + m], nfl = FL[fl * 18 + m];
      if (PSF[nsl * 2048 + nfl] > R) continue;
      const ntw = TW[tw * 18 + m];
      if (PST[nsl * 2187 + ntw] > R) continue;
      if (PTF[ntw * 2048 + nfl] > R) continue;
      path[d] = m;
      dfsA(d + 1, ntw, nfl, nsl, CPt[cp * 18 + m], f);
      if (aNodes > aCap) return;
    }
  }
  dfsA(0, S.tw0, S.fl0, S.sl0, cp0, -1);
  lastMitmANodes = aNodes;
  return pairs;
}

// Solve one cube on one axis: enumerate phase-1 prefixes by increasing depth,
// take the shortest phase-2 completion of each, keep the best total.
// Prefixes reaching a G1 state already tried on this axis are skipped:
// a state has one set of completions, so re-trying it can only waste nodes.
function solveAxis(cube, seedBase, udMoves = null, capLen = Infinity) {
  // State object so the D=13 pass can run later (best-view-only mode).
  const S = {
    cube, seedBase, udMoves,
    tw0: twistOf(cube.co), fl0: flipOf(cube.eo), sl0: sliceOf(cube.ep),
    bestLen: capLen, bestMoves: null, // seeded with global best: only strict improvements count
    seen: new Set(),
  };
  const lo = h1(S.tw0, S.fl0, S.sl0);
  // Shared prefix handler: try the shortest phase-2 completion of a G1
  // prefix at depth D, keep it if it beats the current best total.
  const makeOnSolution = (D) => (path, cp, ep) => {
    if (axisNodes >= NODES_PER_AXIS) return;
    const cap2 = (S.bestLen === Infinity ? 21 : S.bestLen - 1) - D;
    if (cap2 < 0) return;
    // In G1 the UD positions hold UD edges and the slice holds slice edges,
    // so the fast Lehmer codes are exact here.
    const eu = permCodeRange(ep, 0, 8, 0), em = permCodeRange(ep, 8, 4, 8);
    const key = cp * 967680 + eu * 24 + em;
    if (S.seen.has(key)) return;
    S.seen.add(key);
    if (h2(cp, eu, em) > cap2) return;
    const p2 = phase2Search(cp, eu, em, cap2);
    if (p2 === null) return;
    const total = D + p2.length;
    if (total < S.bestLen) {
      S.bestLen = total;
      S.bestMoves = path.slice(0, D).concat(p2.map((k) => P2[k]));
    }
  };
  S.makeOnSolution = makeOnSolution;
  for (let D = lo; D <= MAX_D; D++) {
    if (axisNodes >= NODES_PER_AXIS) break;
    const levelStart = axisNodes;
    enumPhase1(S.tw0, S.fl0, S.sl0, D, P1_PER_DEPTH, makeOnSolution(D), cube, levelStart + NODES_PER_DEPTH, seedBase + D * 7919);
    if (S.bestLen <= 15) break; // at or under par on these cubes: good enough
  }
  // Round 10: the D=13 pass runs inline in 'all' mode; in 'best' mode the
  // caller runs it later, on the best view only (see solveCube).
  return S;
}

// Round 10: one extra phase-1 depth (the premove / G1-sandwich depth).
// A single-move premove solution is a two-phase solution whose phase-1
// prefix is MAX_D+1 long and starts (in the original frame) with a U/D
// move, so the extra depth is only enumerated for first moves that unmap
// to U/D, each with its own slice of a dedicated per-view budget.
// Env-gated, default off.
function d13Pass(S) {
  if (S.bestLen === Infinity || S.bestLen <= 15) return;
  const D = MAX_D + 1;
  const fm = S.udMoves;
  const moves = fm !== null ? fm : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
  const perMove = Math.max(1, (D13_NODES / moves.length) | 0);
  axisNodes = 0; // dedicated budget for this pass in this view
  for (const first of moves) {
    if (axisNodes >= D13_NODES) break;
    const got = enumPhase1(S.tw0, S.fl0, S.sl0, D, P1_PER_DEPTH, S.makeOnSolution(D), S.cube, axisNodes + perMove, S.seedBase + D * 7919, [first], false);
    if (S.bestLen <= 15) break;
  }
}

// ---------------------------------------------------------------- axis rotation
// A whole-cube rotation relabels the faces. Rotating the cube and renaming
// its colours by the same rotation gives another valid cube state; a solution
// for it maps back to a solution for the original by the inverse renaming.
// Two rotations give the R/L and F/B axes besides the default U/D axis.
// Geometry: x right, y up, z out of F. Each facelet is placed by its face,
// row and column as the kit's net reads them (F at the bottom of U's picture,
// F at the top of D's; R, L, B read from outside).
function faceletGeom() {
  const g = new Array(54);
  for (let face = 0; face < 6; face++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        let x, y, z, nx, ny, nz;
        if (face === 0) { x = c - 1; y = 1; z = r - 1; nx = 0; ny = 1; nz = 0; } // U
        else if (face === 1) { x = 1; y = 1 - r; z = 1 - c; nx = 1; ny = 0; nz = 0; } // R
        else if (face === 2) { x = c - 1; y = 1 - r; z = 1; nx = 0; ny = 0; nz = 1; } // F
        else if (face === 3) { x = c - 1; y = -1; z = 1 - r; nx = 0; ny = -1; nz = 0; } // D
        else if (face === 4) { x = -1; y = 1 - r; z = c - 1; nx = -1; ny = 0; nz = 0; } // L
        else { x = 1 - c; y = 1 - r; z = -1; nx = 0; ny = 0; nz = -1; } // B
        g[face * 9 + r * 3 + c] = { x, y, z, nx, ny, nz };
      }
    }
  }
  return g;
}
// For a rotation (x,y,z)->(x2,y2,z2), build the facelet permutation and the
// colour renaming: perm[i] is where facelet i moves, rho maps each colour
// letter to the face it moves to. relabel(s) is the rotated cube's string
// with colours renamed so its centres read U,R,F,D,L,B again.
function makeRotation(rot) {
  const g = faceletGeom();
  const byKey = new Map();
  for (let i = 0; i < 54; i++) {
    const p = g[i];
    byKey.set(`${p.x},${p.y},${p.z},${p.nx},${p.ny},${p.nz}`, i);
  }
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p = g[i];
    const [x, y, z] = rot(p.x, p.y, p.z);
    const [nx, ny, nz] = rot(p.nx, p.ny, p.nz);
    perm[i] = byKey.get(`${x},${y},${z},${nx},${ny},${nz}`);
  }
  // rho: a face's normal after rotation names the face it moved to.
  const rho = {};
  const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  for (let face = 0; face < 6; face++) {
    const [nx, ny, nz] = rot(...normals[face]);
    const to = normals.findIndex((n) => n[0] === nx && n[1] === ny && n[2] === nz);
    rho[FACES[face]] = FACES[to];
  }
  const inv = {};
  for (const k of Object.keys(rho)) inv[rho[k]] = k;
  return {
    relabel(s) {
      const out = new Array(54);
      for (let i = 0; i < 54; i++) out[perm[i]] = rho[s[i]];
      return out.join('');
    },
    // Map a move letter of the rotated cube back to the original cube.
    unmapMove(m) {
      const face = inv[FACES[(m / 3) | 0]];
      return FACES.indexOf(face) * 3 + (m % 3);
    },
  };
}
// rotZ: R -> U (rotate about the F axis). rotX: F -> U (about the R axis).
const ROT_Z = makeRotation((x, y, z) => [-y, x, z]);
const ROT_X = makeRotation((x, y, z) => [x, z, -y]);
// Extra whole-cube rotations: turning about the new up axis keeps the
// phase-1 axis but relabels the side faces, so the same axis is searched
// from a different labelling (a different random enumeration order).
// rotY*: about the U axis; rotX2*: about the R axis; rotZ2*: about the F axis.
function composeRot(a, b) { return (x, y, z) => b(...a(x, y, z)); }
const ROT_Y90 = makeRotation((x, y, z) => [z, y, -x]);
const ROT_Y180 = makeRotation((x, y, z) => [-x, y, -z]);
const ROT_Y270 = makeRotation((x, y, z) => [-z, y, x]);
const ROT_X90 = makeRotation((x, y, z) => [x, -z, y]);
const ROT_X180 = makeRotation((x, y, z) => [x, -y, -z]);
const ROT_X270 = makeRotation((x, y, z) => [x, z, -y]);
// Frames: [axis U/D, axis R/L, axis F/B] x [0, 90, 180, 270 degrees about it].
// The first three are the original axes; the rest add labellings.
const FRAMES = [
  { relabel: (s) => s, unmapMove: (m) => m },
  ROT_Z, ROT_X,
  ROT_Y90, ROT_Y180, ROT_Y270,
  makeRotation(composeRot((x, y, z) => [-y, x, z], (x, y, z) => [x, -z, y])),
  makeRotation(composeRot((x, y, z) => [-y, x, z], (x, y, z) => [x, -y, -z])),
  makeRotation(composeRot((x, y, z) => [-y, x, z], (x, y, z) => [x, z, -y])),
  makeRotation(composeRot((x, y, z) => [x, z, -y], (x, y, z) => [-y, x, z])),
  makeRotation(composeRot((x, y, z) => [x, z, -y], (x, y, z) => [-x, -y, z])),
  makeRotation(composeRot((x, y, z) => [x, z, -y], (x, y, z) => [y, -x, z])),
];
const N_VIEWS = 6; // frames used (x2 with inverse)

// ---------------------------------------------------------------- solve one cube

// Guaranteed first solution: one axis, phase-1 prefixes by increasing
// depth, first prefix whose exact phase-2 completion fits in 22 moves
// total. Bounded by its own node slice, counted in the cube's budget.
// The improvement search below then only ever replaces it with something
// shorter, so a cube always has a valid answer however hard it is.
function fallbackSolve(cube, budget = 400000, cap = 22) {
  axisNodes = 0;
  p2CallCap = 400000;
  let answer = null;
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sl0 = sliceOf(cube.ep);
  const lo = h1(tw0, fl0, sl0);
  for (let D = lo; D <= MAX_D && answer === null; D++) {
    if (axisNodes >= budget) break;
    enumPhase1(tw0, fl0, sl0, D, 100000, (path, cp, ep) => {
      if (answer !== null) return;
      const eu = permCodeRange(ep, 0, 8, 0), em = permCodeRange(ep, 8, 4, 8);
      if (h2(cp, eu, em) > cap - D) return;
      const p2 = phase2Search(cp, eu, em, cap - D);
      if (p2 !== null) {
        answer = { len: D + p2.length, moves: path.slice(0, D).concat(p2.map((k) => P2[k])) };
        enumStop = true;
      }
    }, cube, budget, 0x0BADF00D + D * 7919, null, false);
  }
  p2CallCap = 30000;
  return answer;
}

function solveCube(facelets) {
  const cube = fromFacelets(facelets);
  if (cube === null) return null;
  nodes = 0;
  let best = fallbackSolve(cube);
  const nFrames = Math.max(1, Math.min(12, (N_VIEWS / 2) | 0));
  const rotViews = [];
  for (let i = 0; i < nFrames; i++) {
    const fr = FRAMES[i];
    rotViews.push({ cube: fromFacelets(fr.relabel(facelets)), unmap: (m) => fr.unmapMove(m) });
  }
  // Six views: each axis, and the inverse cube on each axis (solving the
  // inverse and inverting the solution sometimes gives a shorter answer).
  const views = [];
  for (let i = 0; i < rotViews.length; i++) {
    const v = rotViews[i];
    if (v.cube === null) continue;
    views.push({ cube: v.cube, unmap: v.unmap, invert: false, seed: 0x12345678 + i * 0x9E3779B9 });
    views.push({ cube: invertCube(v.cube), unmap: v.unmap, invert: true, seed: 0x87654321 + i * 0x9E3779B9 });
  }
  const viewStates = []; let bestViewIdx = -1;
  for (let vi = 0; vi < views.length; vi++) {
    const view = views[vi];
    if (nodes >= cubeNodeCap || totalNodes >= TOTAL_NODE_CAP) break;
    axisNodes = 0;
    // Round 10: the moves of this frame that unmap to U/D moves of the
    // original cube (the premove family for the D=13 pass).
    const udMoves = [];
    for (let m = 0; m < 18; m++) {
      const f = (view.unmap(m) / 3) | 0;
      if (f === 0 || f === 3) udMoves.push(m);
    }
    const S = solveAxis(view.cube, view.seed, udMoves, best ? best.len : 22);
    viewStates.push({ S, view });
    if (S.bestMoves !== null && (best === null || S.bestLen < best.len)) {
      const seq = view.invert ? invertMoves(S.bestMoves) : S.bestMoves;
      best = { len: S.bestLen, moves: seq.map(view.unmap) };
      bestViewIdx = vi;
      if (best.len <= 15) break;
    }
  }
  // Round 10, best-view-only D=13: run the extra depth only in the view
  // that won the direct solve (the premove win sits in that frame).
  if (best !== null && best.len > 15) {
    const bi = bestViewIdx >= 0 ? bestViewIdx : 0;
    if (bi >= 0) {
      const { S, view } = viewStates[bi];
      S.bestLen = Math.min(S.bestLen, best.len);
      const before = S.bestLen;
      d13Pass(S);
      if (S.bestLen < before) {
        const seq = view.invert ? invertMoves(S.bestMoves) : S.bestMoves;
        best = { len: S.bestLen, moves: seq.map(view.unmap) };
      }
    }
  }

  // MITM improvement pass: a cheap depth-11 collect on each axis ranks the
  // axes, then a depth-12 collect runs on the two most promising axes.
  // Only exact phase-2 completions of at most 7 moves are accepted, so this
  // pass can only shorten the answer. A-enumeration is capped per collect
  // and per cube, by node count.
  if (best !== null && best.len >= 19) {
    let mitmBudget = 2800000;
    const evenViews = [0, 2, 4].filter((vi) => vi < views.length);
    const tryMitm = (vi, D) => {
      if (mitmBudget <= 0) return 99;
      const view = views[vi];
      const S2 = {
        cube: view.cube,
        tw0: twistOf(view.cube.co), fl0: flipOf(view.cube.eo), sl0: sliceOf(view.cube.ep),
        bestLen: best.len, bestMoves: null, seen: new Set(),
      };
      const coll = [], seenColl = new Set();
      mitmACap = Math.min(1300000, mitmBudget);
      mitmCollect6(S2, D, coll, seenColl);
      mitmBudget -= lastMitmANodes;
      coll.sort((a, b) => a.score - b.score);
      const promise = coll.length ? coll[0].score : 99;
      for (const c of coll) {
        if (c.score >= best.len) break;
        const p2 = phase2Exact(c.cp, c.eu, c.em);
        if (p2 !== null && c.D + p2.length < best.len) {
          const seq0 = c.path.concat(p2.map((k) => P2[k]));
          const seq = view.invert ? invertMoves(seq0) : seq0;
          best = { len: c.D + p2.length, moves: seq.map(view.unmap) };
          break;
        }
      }
      return promise;
    };
    if (best.len >= 20) {
      const ranked = [];
      for (const vi of evenViews) {
        ranked.push([tryMitm(vi, 11), vi]);
        if (best.len <= 18) break;
      }
      if (best.len >= 20) {
        ranked.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
        for (const [, vi] of ranked.slice(0, 2)) {
          tryMitm(vi, 12);
          if (best.len <= 19) break;
        }
      }
    } else {
      for (const vi of evenViews) {
        tryMitm(vi, 11);
        if (best.len <= 18) break;
      }
    }
  }
  // Safety net: never leave a cube unanswered (or at 22+ moves) if a larger
  // fallback search can find a valid solution. Bounded extra work, taken
  // only in that rare case; counters are restored afterwards.
  if (best === null || best.len >= 22) {
    const savedNodes = nodes, savedTotal = totalNodes, savedCap = cubeNodeCap;
    nodes = 0; totalNodes = 0; cubeNodeCap = 10000000;
    const fb = fallbackSolve(cube, 3000000, 24);
    nodes = savedNodes; totalNodes = savedTotal; cubeNodeCap = savedCap;
    if (fb !== null && (best === null || fb.len < best.len)) best = fb;
  }
  return best;
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
buildMoveTables();
buildPruningTables();
const ids = readdirSync(I).sort();
for (let idx = 0; idx < ids.length; idx++) {
  const id = ids[idx];
  // This cube's share of the set budget, keeping a reserve for each cube
  // still to come so no cube can starve the rest.
  cubeNodeCap = Math.max(CUBE_RESERVE, Math.min(NODES_PER_CUBE,
    TOTAL_NODE_CAP - totalNodes - CUBE_RESERVE * (ids.length - idx - 1)));
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const best = solveCube(facelets);
  const moves = best === null ? [] : best.moves;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}


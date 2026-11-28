// A faster drop-in for makefun-diff 1.0.0: run(input) returns, for { old, new },
// exactly the patch makefun-diff returns, but computed with a flat-array Myers
// search over interned line ids instead of the reference's linked-list paths.
//
// The rule, restated from the bounty: a text is cut after every "\n" (a "\r" is
// part of its line) and a last line with no "\n" is a line too. The common prefix
// of lines is kept, then the common suffix of what is left. Between them Myers's
// greedy search runs from the first lines: for d = 0, 1, 2, ... edits and each
// diagonal k = x - y from -d to d in steps of 2, the furthest point a path of d
// edits reaches on k is one old line past the furthest (d-1)-point on diagonal
// k - 1 (a deletion) or one new line past the furthest (d-1)-point on diagonal
// k + 1 (an insertion), whichever lies further into the old text, and the
// deletion when both reach the same point; a move past the end of either text is
// no candidate. From that point the path follows every run of lines equal in
// both as far as it goes. The first path to reach both ends is the script.
//
// The search below is that rule exactly, with changes of representation only:
// lines are interned to small integers (equality is one integer compare, and
// the repeated lines that fill these texts share one id), and the furthest
// point per diagonal is kept in one flat triangular array (row d starts at
// d*d, one entry per diagonal), so the script is recovered by walking those
// rows backwards with the same deletion-on-tie rule the forward search used.
// No diagonal is pruned, no edge is skipped, and the patch is built from the
// recovered script by the same hunk rule (3 kept lines of context, runs at most
// 6 kept lines apart share a hunk, deletions before insertions inside a run,
// "%" after a line with no trailing newline).

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DEL = 1;
const INS = 2;

/** Split a text into interned line ids. Lines are split after every "\n"; a last line with no "\n" is a line too. */
function tokenize(text, interner) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const ids = new Int32Array(last + 1);
  let n = 0;
  for (let i = 0; i < last; i++) {
    // A line with its "\n": keyed by its content alone, so no new string is
    // built for the lookup; the "\n" is recorded beside the id instead.
    const part = parts[i];
    let id = interner.nl.get(part);
    if (id === undefined) {
      id = interner.next++;
      interner.nl.set(part, id);
      interner.part.push(part);
      interner.hasNl.push(1);
    }
    ids[n++] = id;
  }
  if (parts[last] !== '') {
    // The last line, with no "\n": a different line from the same content
    // with one, so it gets its own id.
    const part = parts[last];
    let id = interner.bare.get(part);
    if (id === undefined) {
      id = interner.next++;
      interner.bare.set(part, id);
      interner.part.push(part);
      interner.hasNl.push(0);
    }
    ids[n++] = id;
  }
  return ids.subarray(0, n);
}

/**
 * The edit script of a into b as a flat list of op codes (KEEP/DEL/INS, one per
 * line, in order), by the greedy Myers search above. a and b are Int32Arrays of
 * interned line ids, already prefix/suffix trimmed, both non-empty.
 */
function myersOps(a, b) {
  const n = a.length;
  const m = b.length;
  // flat holds every row: row d starts at d*d and holds, for k = -d..d step 2
  // at index k + d, the old-lines-consumed count x of the furthest post-snake
  // point on diagonal k after d edits, or -1 when no path of d edits reaches
  // that diagonal at all. The array grows by doubling when the search runs
  // past its capacity.
  let flat = new Int32Array(2048 * 2048);
  flat.fill(-1);
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) { x++; y++; }
  flat[0] = x;
  let dFound = -1;
  let kFound = 0;
  if (x < n || y < m) {
    outer: for (let d = 1; ; d++) {
      const need = d * d + 2 * d + 1;
      if (need > flat.length) {
        const grown = new Int32Array(flat.length * 2);
        grown.fill(-1);
        grown.set(flat);
        flat = grown;
      }
      const prevBase = (d - 1) * (d - 1);
      const curBase = d * d;
      for (let k = -d; k <= d; k += 2) {
        // Deletion candidate: from diagonal k - 1 at d - 1, one old line more.
        // Its index in the previous row is k + d - 2.
        let delReach = -1;
        if (k > -d) {
          const delX = flat[prevBase + k + d - 2];
          if (delX >= 0 && delX < n) delReach = delX + 1;
        }
        // Insertion candidate: from diagonal k + 1 at d - 1, one new line more.
        // Its index in the previous row is k + d.
        let insReach = -1;
        if (k < d) {
          const insX = flat[prevBase + k + d];
          if (insX >= 0 && insX - (k + 1) < m) insReach = insX;
        }
        let cx;
        if (delReach >= 0 && (insReach < 0 || delReach >= insReach)) cx = delReach;
        else if (insReach >= 0) cx = insReach;
        else continue;
        let cy = cx - k;
        while (cx < n && cy < m && a[cx] === b[cy]) { cx++; cy++; }
        flat[curBase + k + d] = cx;
        if (cx >= n && cy >= m) { dFound = d; kFound = k; break outer; }
      }
    }
  } else {
    dFound = 0;
  }

  // Walk the rows backwards, re-deciding each step with the same rule the
  // forward search used, so the recovered script is the first path that
  // reached both ends. Ops are collected back to front, then reversed.
  const opsRev = [];
  if (dFound > 0) {
    let k = kFound;
    for (let d = dFound; d >= 1; d--) {
      const prevBase = (d - 1) * (d - 1);
      const curX = flat[d * d + k + d];
      let delReach = -1;
      if (k > -d) {
        const delX = flat[prevBase + k + d - 2];
        if (delX >= 0 && delX < n) delReach = delX + 1;
      }
      let insReach = -1;
      if (k < d) {
        const insX = flat[prevBase + k + d];
        if (insX >= 0 && insX - (k + 1) < m) insReach = insX;
      }
      const isDel = delReach >= 0 && (insReach < 0 || delReach >= insReach);
      const preX = isDel ? delReach : insReach;
      // The snake after that step ran from preX to curX: those lines are kept.
      for (let i = curX - 1; i >= preX; i--) opsRev.push(KEEP);
      opsRev.push(isDel ? DEL : INS);
      k = isDel ? k - 1 : k + 1;
    }
    // The d = 0 snake, from the start to flat[0].
    const firstX = flat[0];
    for (let i = firstX - 1; i >= 0; i--) opsRev.push(KEEP);
  } else {
    const firstX = flat[0];
    for (let i = firstX - 1; i >= 0; i--) opsRev.push(KEEP);
  }
  opsRev.reverse();
  return opsRev;
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const interner = { nl: new Map(), bare: new Map(), part: [], hasNl: [], next: 0 };
  const a = tokenize(input.old, interner);
  const b = tokenize(input.new, interner);
  const n = a.length;
  const m = b.length;
  const part = interner.part;
  const hasNl = interner.hasNl;

  // Fast path for identical texts: the first line alone.
  if (input.old === input.new) {
    return `${FORMAT} old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  // Runs of the edit script: [{ kind, count }], in order. KEEP/DEL/INS as
  // numbers here, matching the op codes myersOps returns.
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const lastRun = runs[runs.length - 1];
    if (lastRun !== undefined && lastRun.kind === kind) lastRun.count += count;
    else runs.push({ kind, count });
  };
  if (prefix > 0) pushRun(KEEP, prefix);
  const midA = a.subarray(prefix, n - suffix);
  const midB = b.subarray(prefix, m - suffix);
  if (midA.length === 0) {
    // Only insertions between the prefix and the suffix.
    pushRun(INS, midB.length);
  } else if (midB.length === 0) {
    // Only deletions between the prefix and the suffix.
    pushRun(DEL, midA.length);
  } else {
    const ops = myersOps(midA, midB);
    for (const op of ops) pushRun(op, 1);
  }
  if (suffix > 0) pushRun(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  // A line as the patch writes it: its op, the line, a newline, and "%" on a
  // line of its own when the line had none. The op and the line go into the
  // output as separate pieces so no combined string is built per line.
  const written = (op, id) => {
    out.push(op);
    out.push(part[id]);
    out.push(hasNl[id] ? '\n' : '\n%\n');
  };
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) written('=', a[at]);
      for (let i = 0; i < c.dels; i++) written('-', a[c.o + i]);
      for (let i = 0; i < c.ins; i++) written('+', b[c.p + i]);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) written('=', a[at]);
  }
  return out.join('');
}

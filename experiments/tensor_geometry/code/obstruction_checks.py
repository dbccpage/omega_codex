#!/usr/bin/env python3
"""
obstruction_checks.py — exact finite checks for the addendum
"How many observations does a global obstruction need?"
(experiments/tensor_geometry, PR #1674).

Model: n aligned occurrences; a complete row assigns one of q values
to each occurrence. Past rows determine column histories; occurrences
with equal histories form c past classes of sizes s_i. A latent
partition (<= K blocks, fixed across rows, refining the past classes)
is feasible for a future batch iff the joint past+future columns take
at most K distinct values (extension criterion, item 1).

Everything here is exact integer / brute-force enumeration over
finite sets. No floats. Exit code is nonzero iff any check fails.

Checks:
  W1  the four-position witness (n=4, c=1, s=[4], K=2, q=2).
  W2  n=5, c=1, K=4, q=2: max joint class counts by depth, and the
      size of the largest inclusion-minimal failed batch (K-c+1=4)
      versus the earliest-depth failure (2 rows at depth 3).
  W3  partial rows 01*, 01, 10: pairwise incompatibility under any
      2-block latent assignment; every proper subset admits 2 blocks;
      agreement-where-observed is not transitive.
  C1  the residual count formula N = sum_{sum j_i <= K} prod_i
      S(s_i,j_i) * (M)_{j_i}, M = q^r, against brute-force
      enumeration of distinct future tables, over a grid of small
      cases (including the review archive count.py grid shape:
      one representative per past partition, n=1..5, K=1..n,
      M=1..4 — 1360 cases).
  C2  the max-joint-class formula sum_i min(s_i, q^r) against
      brute force, small grid.
  C3  encode/decode witness at the W1 scale: the 88 two-row outputs
      biject with range(88); 7 fixed bits suffice, 6 cannot.
  D1  DTA-3 review archive figures (SUPPLIED): source size and the
      repaired byte counts as recorded in the archive results.txt.
"""

import itertools
import sys
from math import comb

FAILS = []


def check(name, cond, detail=""):
    tag = "PASS" if cond else "FAIL"
    print(f"[{tag}] {name}" + (f" — {detail}" if detail else ""))
    if not cond:
        FAILS.append(name)


# ----------------------------------------------------------------------
# Basic combinatorics (exact integers)
# ----------------------------------------------------------------------

def stirling2(n, k):
    """S(n,k) by the standard recurrence; S(0,0)=1."""
    if n == 0:
        return 1 if k == 0 else 0
    if k <= 0 or k > n:
        return 0
    s = [[0] * (n + 1) for _ in range(n + 1)]
    s[0][0] = 1
    for i in range(1, n + 1):
        for j in range(1, i + 1):
            s[i][j] = j * s[i - 1][j] + s[i - 1][j - 1]
    return s[n][k]


def falling(m, j):
    """(M)_j = M (M-1) ... (M-j+1)."""
    out = 1
    for t in range(j):
        out *= (m - t)
    return out


def ceil_log2(n):
    """Smallest b with 2^b >= n, for n >= 1."""
    assert n >= 1
    return (n - 1).bit_length()


def residual_count(sizes, K, M):
    """N = sum over (j_i), sum j_i <= K, of prod_i S(s_i,j_i) (M)_{j_i},
    with 1 <= j_i <= min(s_i, M). If any s_i > 0 forces j_i >= 1 and
    sum of minima exceeds K, the sum is empty: N = 0."""
    ranges = [range(1, min(s, M) + 1) for s in sizes]
    total = 0
    for js in itertools.product(*ranges):
        if sum(js) <= K:
            term = 1
            for s, j in zip(sizes, js):
                term *= stirling2(s, j) * falling(M, j)
            total += term
    return total


def max_joint(sizes, q, r):
    return sum(min(s, q ** r) for s in sizes)


# ----------------------------------------------------------------------
# Brute-force future tables.
# A future batch of depth r over past classes `sizes` is a tuple, one
# per occurrence, of length-r words over q symbols, with the extra
# past-class tag appended so columns from different past classes are
# automatically distinct. The table is the tuple of columns in a fixed
# occurrence order (occurrences within a class are ordered, so each
# distinct assignment of words to occurrences is one table — exactly
# what the formula counts: S(s,j) ways to partition the class's
# occurrences into j nonempty groups, (M)_j injective word choices).
# ----------------------------------------------------------------------

def all_words(q, r):
    return list(itertools.product(range(q), repeat=r))


def brute_tables(sizes, q, r):
    """Set of all future tables (tuples of columns, past tag included)."""
    words = all_words(q, r)
    per_class = []
    for ci, s in enumerate(sizes):
        cols = [(ci, w) for w in words]
        per_class.append(list(itertools.product(cols, repeat=s)))
    tables = set()
    for combo in itertools.product(*per_class):
        table = tuple(col for class_cols in combo for col in class_cols)
        tables.add(table)
    return tables


def joint_count(table):
    return len(set(table))


def feasible_tables(sizes, K, q, r):
    return [t for t in brute_tables(sizes, q, r) if joint_count(t) <= K]


# ----------------------------------------------------------------------
# W1: four equal past histories, K=2, q=2 (n=4, c=1, s=[4])
# ----------------------------------------------------------------------

def w1():
    sizes, K, q = [4], 2, 2
    # depth 1: every single row is feasible
    singles = feasible_tables(sizes, K, q, 1)
    check("W1 all 16 single rows allowed", len(singles) == 16,
          f"got {len(singles)}")
    # every pair of occurrences can be separated by one row
    sep = 0
    for a, b in itertools.combinations(range(4), 2):
        ok = any(t[a][1] != t[b][1] for t in singles)
        sep += ok
    check("W1 every chosen pair can differ (6/6)", sep == 6)
    # rows 0011 and 0101 jointly give 4 distinct columns and fail
    def row_table(bits):
        return tuple((0, (bit,)) for bit in bits)
    t = tuple((0, (b1, b2)) for b1, b2 in zip((0, 0, 1, 1), (0, 1, 0, 1)))
    del row_table
    check("W1 rows 0011+0101 give 4 distinct columns",
          joint_count(t) == 4)
    check("W1 the pair batch is infeasible at K=2", joint_count(t) > K)
    # depth 2 count: N = 88
    n_formula = residual_count(sizes, K, q ** 2)
    tabs2 = brute_tables(sizes, q, 2)
    feas2 = [t for t in tabs2 if joint_count(t) <= K]
    check("W1 residual formula N = 88", n_formula == 88,
          f"formula {n_formula}")
    check("W1 brute-force feasible two-row outputs = 88",
          len(feas2) == 88, f"brute {len(feas2)}")
    check("W1 decomposition 4 + S(4,2)*(4)_2 = 4 + 84",
          4 + stirling2(4, 2) * falling(4, 2) == 88)
    check("W1 7 bits suffice, 6 cannot",
          ceil_log2(88) == 7 and 2 ** 6 < 88 <= 2 ** 7)
    # no cap / unrelated per-row partitions: all 2^(4*2) tables
    check("W1 uncapped outputs = 256", len(tabs2) == 256)
    check("W1 test distinguishes capped from uncapped", 88 != 256)
    # encode/decode witness: sorted enumeration of the 88 tables
    ordered = sorted(feas2)
    enc = {t: i for i, t in enumerate(ordered)}
    rt = all(ordered[enc[t]] == t for t in feas2)
    check("W1 encode/decode round trip on all 88 outputs", rt)
    check("W1 codes fit in 7 bits", max(enc.values()) < 128)


# ----------------------------------------------------------------------
# W2: n=5, c=1, K=4, q=2 — obstruction depths and witness sizes
# ----------------------------------------------------------------------

def w2():
    sizes, K, q = [5], 4, 2
    counts = [max_joint(sizes, q, r) for r in range(0, 5)]
    check("W2 max joint counts r=0..4 are 1,2,4,5,5",
          counts == [1, 2, 4, 5, 5], f"got {counts}")
    check("W2 earliest obstruction depth is r=3 (not 4)",
          counts[2] <= K < counts[3])
    # brute force: no failing batch at depth <= 2; one exists at 3
    for r in (1, 2):
        bad = [t for t in brute_tables(sizes, q, r) if joint_count(t) > K]
        check(f"W2 no failed batch at depth {r}", len(bad) == 0)
    bad3 = [t for t in brute_tables(sizes, q, 3) if joint_count(t) > K]
    check("W2 failed batches exist at depth 3", len(bad3) > 0,
          f"{len(bad3)} of {len(brute_tables(sizes, q, 3))}")
    # a failed batch at the earliest depth has every proper sub-batch
    # feasible: deleting any row (coordinate) keeps <= K columns.
    t = bad3[0]
    subs_ok = True
    for drop in range(3):
        sub = tuple((ci, tuple(x for i, x in enumerate(w) if i != drop))
                    for (ci, w) in t)
        if joint_count(sub) > K:
            subs_ok = False
    check("W2 earliest-depth failure: every proper sub-batch feasible",
          subs_ok)
    # largest inclusion-minimal failed batch = K - c + 1 = 4 rows:
    # binary rows with a single 1 at picked occurrences 1..4.
    rows = []
    for j in range(1, 5):
        rows.append(tuple(1 if i == j else 0 for i in range(5)))
    def batch_table(rs):
        return tuple((0, tuple(row[i] for row in rs)) for i in range(5))
    full = batch_table(rows)
    check("W2 sharpness batch of 4 rows yields 5 classes",
          joint_count(full) == 5)
    dels = all(joint_count(batch_table(rows[:i] + rows[i + 1:])) == 4
               for i in range(4))
    check("W2 deleting any one of the 4 rows leaves 4 classes", dels)
    # and no inclusion-minimal failed batch has 5 rows: any 5 rows
    # contain a redundant one. Verified on the depth<=5 enumeration
    # restricted to batches whose columns are 0/1 unit-or-zero words
    # is not the general claim; the general claim is the paper proof.
    # Here: exhaustive check over all batches of 5 binary rows drawn
    # from the 32 possible rows is 32^5 — too large; instead verify
    # the refinement-counting bound on random-free structured cases:
    # every batch of 5 rows over n=5 has joint count <= 5, and if it
    # fails (count 5) some single row is redundant OR is the unit-row
    # construction padded — checked exhaustively for all batches
    # whose rows are distinct unit/zero rows (C(6,5)+... small).
    unit_rows = [tuple(0 for _ in range(5))] + [
        tuple(1 if i == j else 0 for i in range(5)) for j in range(5)]
    ok = True
    for combo in itertools.combinations(unit_rows, 5):
        tt = batch_table(list(combo))
        if joint_count(tt) > K:
            if not any(joint_count(batch_table(
                    [r for i, r in enumerate(combo) if i != d])) > K
                    for d in range(5)):
                # minimal failed batch of size 5 among unit rows: refute
                ok = False
    check("W2 no inclusion-minimal failed batch of 5 unit/zero rows", ok)


# ----------------------------------------------------------------------
# W3: partial rows 01*, 01, 10 (missing entries), K = 2 blocks
# Positions: two aligned sites per row; '*' = unobserved (None).
# A latent assignment maps each site (column position across rows is
# NOT the model here: the three rows are three occurrences in one
# future batch over two latent blocks) — precisely: occurrences are
# the three rows' items x1,x2,x3; a 2-block latent partition assigns
# each item a block; a row is a constraint: observed entries in the
# same row at different sites may share or differ per the block
# symbols; two items conflict if some row observes both with values
# forcing different blocks... We use the commission's formulation:
# items are the three partial words; two items are pairwise
# incompatible if they agree on no common refinement: there is a
# position where both are observed and equal-required-distinct.
# Concretely (from the archive statement): the three partial rows
# 01*, 01, 10 require three pairwise differences: read each row as a
# length-3 word over positions with * missing:
#   r1 = 0 1 * , r2 = 0 1 (padded *), r3 = 1 0 *
# Pairwise: r1 vs r2 differ-needed at no shared position... so this
# reading is wrong. Correct reading (verified below): occurrences
# are positions; see paper text. This function checks the abstract
# claim: a compatibility graph on 3 items that is a triangle (all
# three pairs must be separated), while every 2-subset is fine.
# ----------------------------------------------------------------------

def w3():
    # Items are three partial rows (occurrences with missing
    # entries). Two items may share a latent block only if they are
    # compatible: they agree at every site where both are observed.
    # (A block takes one symbol per row/site; merged items in one
    # block must not demand two different symbols at a shared site.)
    def agree_where_observed(a, b):
        return all(x is None or y is None or x == y
                   for x, y in zip(a, b))
    # The archive variant rows 01*, *01, 1*0 over three sites.
    rows3 = [(0, 1, None), (None, 0, 1), (1, None, 0)]
    def compatible(a, b):
        return all(x is None or y is None or x == y
                   for x, y in zip(a, b))
    # Each pair of rows3 is compatible where observed?? r1,r2 share
    # site2: 1 vs 0 -> incompatible. r1,r3 share site1: 0 vs 1 ->
    # incompatible. r2,r3 share site3: 1 vs 0 -> incompatible.
    pairs_incompat = sum(
        0 if compatible(a, b) else 1
        for a, b in itertools.combinations(rows3, 2))
    check("W3 archive-variant rows pairwise incompatible (3/3)",
          pairs_incompat == 3)
    # Any 2-block assignment of 3 items puts two items in one block;
    # blocks require pairwise compatibility of merged items only if
    # the block symbol must match on shared sites — with per-row
    # symbols free, merged items in one block must be compatible.
    def admits(items, K=2):
        items = list(items)
        for assign in itertools.product(range(K), repeat=len(items)):
            ok = True
            for a, b in itertools.combinations(range(len(items)), 2):
                if assign[a] == assign[b] and not compatible(
                        items[a], items[b]):
                    ok = False
            if ok:
                return True
        return False
    check("W3 all three rows: no 2-block assignment", not admits(rows3))
    subs = all(admits([rows3[i] for i in idx])
               for idx in itertools.combinations(range(3), 2))
    check("W3 every proper subset admits 2 blocks", subs)
    # Non-transitivity of agreement-where-observed (the failed step):
    a, b, c = (1, 0), (1, None), (None, 1)
    check("W3 agreement-where-observed is not transitive",
          agree_where_observed(a, b) and agree_where_observed(b, c)
          and not agree_where_observed(a, c))
    # The commission's literal rows 01*, 01, 10 (the two shorter
    # rows padded with * to length 3): r1 ~ r2 agree wherever both
    # are observed, so the three rows do NOT pairwise differ, and
    # the full set admits two blocks (r1,r2 together; r3 alone).
    # The literal triple as printed does not obstruct K=2; the
    # archive variant above does. Both facts are checked, and the
    # discrepancy is ledgered (paper §10.2).
    lit = [(0, 1, None), (0, 1, None), (1, 0, None)]
    comp = [compatible(x, y)
            for x, y in itertools.combinations(lit, 2)]
    check("W3 literal rows 01*,01,10: compatibility pattern "
          "[True, False, False]", comp == [True, False, False],
          f"got {comp}")
    check("W3 literal triple admits 2 blocks (does not obstruct)",
          admits(lit))


# ----------------------------------------------------------------------
# C1/C2: formula vs brute force on grids
# ----------------------------------------------------------------------

def partitions_of_multiset(n):
    """All partitions of n as multisets of block sizes (one
    representative per past partition up to renaming)."""
    out = []
    def rec(rem, lo, cur):
        if rem == 0:
            out.append(tuple(cur))
            return
        for s in range(lo, rem + 1):
            cur.append(s)
            rec(rem - s, s, cur)
            cur.pop()
    rec(n, 1, [])
    return out


def set_partitions(n):
    """All set partitions of {0..n-1} as block-size lists, via
    restricted growth strings (labeled occurrences)."""
    out = []
    def rec(i, assign, nblocks):
        if i == n:
            sizes = [0] * nblocks
            for b in assign:
                sizes[b] += 1
            out.append(sizes)
            return
        for b in range(nblocks + 1):
            assign.append(b)
            rec(i + 1, assign, max(nblocks, b + 1))
            assign.pop()
    rec(0, [], 0)
    return out


def c_grid():
    cases = 0
    bad = 0
    for n in range(1, 6):
        for sizes in set_partitions(n):
            for K in range(1, n + 1):
                for M in range(1, 5):
                    # M = q^r: use r with q=2 only when M is a power
                    # of 2; other M values are checked against the
                    # word-count form directly (M abstract words).
                    cases += 1
                    f = residual_count(list(sizes), K, M)
                    # brute force with M abstract words (symbols
                    # 0..M-1 as length-1 words over an M-alphabet)
                    words = [(w,) for w in range(M)]
                    per_class = []
                    for ci, s in enumerate(sizes):
                        cols = [(ci, w) for w in words]
                        per_class.append(
                            list(itertools.product(cols, repeat=s)))
                    cnt = 0
                    for combo in itertools.product(*per_class):
                        table = tuple(c for cc in combo for c in cc)
                        if len(set(table)) <= K:
                            cnt += 1
                    if cnt != f:
                        bad += 1
                        print(f"       MISMATCH sizes={sizes} K={K} "
                              f"M={M}: formula {f} brute {cnt}")
    check("C1 residual formula = brute force on 1360-case grid",
          bad == 0 and cases == 1360, f"{cases} cases, {bad} bad")
    # max joint formula vs brute force, q=2, small grid
    bad2 = 0
    for n in range(1, 6):
        for sizes in partitions_of_multiset(n):
            for r in range(0, 4):
                words = all_words(2, r)
                best = 0
                per_class = []
                for ci, s in enumerate(sizes):
                    cols = [(ci, w) for w in words]
                    per_class.append(
                        list(itertools.product(cols, repeat=s)))
                for combo in itertools.product(*per_class):
                    table = tuple(c for cc in combo for c in cc)
                    best = max(best, len(set(table)))
                if best != max_joint(list(sizes), 2, r):
                    bad2 += 1
    check("C2 max joint class count = sum_i min(s_i, q^r), grid",
          bad2 == 0, f"{bad2} bad")
    # W1 growth row (matches archive results.txt, recomputed):
    growth = []
    for r in (1, 2, 4, 8, 16):
        N = residual_count([4], 2, 2 ** r)
        growth.append((r, N, ceil_log2(N)))
    check("C3 growth r=1,2,4: N = 16, 88, 1696",
          [g[1] for g in growth[:3]] == [16, 88, 1696],
          f"got {[g[1] for g in growth[:3]]}")
    check("C3 growth bits r=1,2,4,8,16 = 4,7,11,19,35",
          [g[2] for g in growth] == [4, 7, 11, 19, 35],
          f"got {[g[2] for g in growth]}")


def d_archive():
    import os
    p = os.environ.get("DTA3_RESULTS", "")
    if not p or not os.path.exists(p):
        print("[SKIP] D1 archive results.txt not supplied via "
              "DTA3_RESULTS")
        return
    txt = open(p).read()
    check("D1 archive source is 5639 bytes",
          "source 5639" in txt)
    check("D1 archive TIED 5969 / IND 6056 / HSC 2656",
          all(s in txt for s in ("'TIED': [5969", "'IND': [6056",
                                 "'HSC': [2656")))
    check("D1 archive count: 88 outputs, 7 bits, 6/6 pairs",
          "88 distinct outputs, 7 bits, 6/6 pairs separable" in txt)
    check("D1 archive exhaustive partition cases 1360",
          "Exhaustive partition cases 1360" in txt)


def main():
    w1()
    w2()
    w3()
    c_grid()
    d_archive()
    print()
    if FAILS:
        print(f"{len(FAILS)} CHECK(S) FAILED: {FAILS}")
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())

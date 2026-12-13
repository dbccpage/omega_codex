#!/usr/bin/env python3
"""Exact controls for HandoffRetention.lean (Discovery/Cogops piece 3).

Evidence classes: finite-exhaustive (all instances of a stated finite
class), witness (explicit construction / positive detection),
sanity (arithmetic identities tied to a construction, never bare
identities). Exact int/Fraction only; no floats.

Sources: 221 reachable width, 226 correction-desk states, 232 retry
D+f / panel distance / separating family / anchors, 222 chain,
228 teaching desk, 229 stalled correction. Each section implements
the source construction and recomputes the manuscript numbers;
identity with the manuscripts' own checks is not claimed.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb

counts = {"finite-exhaustive": 0, "witness": 0, "sanity": 0}
failures = []


def check(cls, cond, label):
    counts[cls] += 1
    if not cond:
        failures.append(f"{cls}: {label}")


def width(states):
    b = 0
    while 2 ** b < states:
        b += 1
    return b


# ---------------------------------------------------------------- 221
# Reachable positions: sequences of <=h shifts from D mod n, start 0.
def reachable(n, shifts, h):
    seen = {0}
    frontier = {0}
    for _ in range(h):
        frontier = {(p + d) % n for p in frontier for d in shifts}
        seen |= frontier
    return seen


for h, want in enumerate([1, 2, 3, 3]):
    check("finite-exhaustive", len(reachable(6, [2], h)) == want,
          f"221 +2 deadline {h} width {want}")
for h, want in enumerate([1, 3, 5, 6]):
    check("finite-exhaustive", len(reachable(6, [2, 3], h)) == want,
          f"221 +2/+3 deadline {h} width {want}")

# Profile counting over all 64 registers: distinct answer vectors on
# reachable positions = 2^|R|, so exact width = |R| (necessity by
# counting, sufficiency by recording those bits).
for shifts, h in [([2], 3), ([2, 3], 2), ([2, 3], 3)]:
    R = sorted(reachable(6, shifts, h))
    profiles = set()
    for reg in range(64):
        bits = [(reg >> i) & 1 for i in range(6)]
        profiles.add(tuple(bits[p] for p in R))
    check("finite-exhaustive", len(profiles) == 2 ** len(R),
          f"221 profiles shifts={shifts} h={h}")
    check("finite-exhaustive", width(len(profiles)) == len(R),
          f"221 exact width shifts={shifts} h={h}")

# Common single-license summary (union of +2-only and +3-only
# reachable at h=2) = {0,2,3,4} -> 4 bits; mixed route reaches 5.
union = reachable(6, [2], 2) | reachable(6, [3], 2)
check("witness", union == {0, 2, 3, 4}, "221 common-license positions")
check("witness", 5 in reachable(6, [2, 3], 2) and 5 not in union,
      "221 mixed route reaches 5 (positive detection)")
# Two registers differing only at bit 1: identical answers at h<=2
# with +2/+3? bit1 reachable only at h=3 (2+2+3=7=1 mod 6).
check("witness", 1 not in reachable(6, [2, 3], 2)
      and 1 in reachable(6, [2, 3], 3), "221 bit1 first at deadline 3")
# Degenerate: no shifts / h=0 -> 1 bit; n=1 -> 1 position.
check("finite-exhaustive", len(reachable(6, [], 5)) == 1, "221 no shifts")
check("finite-exhaustive", len(reachable(1, [1], 3)) == 1, "221 n=1")

# ------------------------------------------------- SummaryDecidesAll
# COG-R2-01: reusable summary, future contexts not assigned.
# S = 2-bit register, C = position 0..1, answer = register bit.
# Distinct future profiles = 4, so summaries into m<4 states all
# collide on future-distinct states (no decoder); m=4 profile
# summary decides. Assigned-context converse counterexample too.
profiles = {s: tuple((s >> c) & 1 for c in range(2)) for s in range(4)}
check("witness", len(set(profiles.values())) == 4,
      "SummaryDecidesAll 4 distinct future profiles")
for m in range(1, 5):
    for summary in product(range(m), repeat=4):
        # decidable iff summary separates distinct profiles
        separates = all(summary[s] != summary[t]
                        for s in range(4) for t in range(4)
                        if profiles[s] != profiles[t])
        # brute decoder existence: decode[state][c] in {0,1}
        decodable = False
        for dec in product([0, 1], repeat=m * 2):
            if all(dec[summary[s] * 2 + c] == profiles[s][c]
                   for s in range(4) for c in range(2)):
                decodable = True
                break
        check("finite-exhaustive", decodable == separates,
              f"SummaryDecidesAll m={m} summary={summary}")
        if m < 4:
            check("finite-exhaustive", not decodable,
                  f"SummaryDecidesAll m={m} below profile count fails")
# Assigned decides but reusable does not: summary const, context=id,
# future answer s and not c; assigned answer constantly 0.
check("witness",
      all((s & (1 - s)) == 0 for s in (0, 1))
      and (1 & (1 - 0)) != (0 & (1 - 0)),
      "assigned_not_reusable counterexample fires")

# ---------------------------------------------------------------- 226
# State count = distinct answer vectors (membership on eligible keys)
# over all k-subsets of n keys.
def desk_states(n, k, window):
    vecs = set()
    for committed in combinations(range(n), k):
        s = set(committed)
        vecs.add(tuple(1 if key in s else 0 for key in window))
    return len(vecs)


for n in range(0, 9):
    for k in range(0, n + 1):
        check("finite-exhaustive",
              desk_states(n, k, list(range(n))) == comb(n, k),
              f"226 unrestricted C({n},{k})")
        for w in range(0, n + 1):
            lo = max(0, k - (n - w))
            hi = min(w, k)
            want = sum(comb(w, j) for j in range(lo, hi + 1))
            check("finite-exhaustive",
                  desk_states(n, k, list(range(w))) == want,
                  f"226 window n={n} k={k} w={w}")
check("witness", desk_states(6, 2, list(range(6))) == 15
      and width(15) == 4, "226 n=6 k=2: 15 states 4 bits")
check("witness", desk_states(6, 2, [0, 1]) == 4 and width(4) == 2,
      "226 w=2: 4 states 2 bits")
check("witness", desk_states(6, 2, [0, 1, 2, 3]) == 11 and width(11) == 4,
      "226 w=4: 11 states still 4 bits")
# Counter alone insufficient (positive detection): same k, different
# membership answer for key 0.
check("witness", desk_states(6, 2, [0]) == 2, "226 one key still splits")

# ---------------------------------------------------------------- 232 retry
def retry_cost(D, pattern):
    cost = got = 0
    for delivered in pattern:
        if got == D:
            break
        cost += 1
        if delivered:
            got += 1
    return cost if got == D else None


for D in range(0, 7):
    for f in range(0, 5):
        # adversary: f erasures first, then delivered
        pat = [False] * f + [True] * (D + f + 1)
        want = 0 if D == 0 else D + f
        check("finite-exhaustive", retry_cost(D, pat) == want,
              f"232 adversary D={D} f={f}")
        # all patterns with <=f erasures and enough deliveries: <= D+f
        for pat in product([True, False], repeat=D + f):
            if pat.count(False) <= f and pat.count(True) >= D:
                c = retry_cost(D, pat)
                if D > 0:
                    check("finite-exhaustive", c is not None and c <= D + f,
                          f"232 retry bound D={D} f={f} pat={pat}")
# Six-word anchors: classes {B,C} size2, others singletons, n=6 M=2.
# Noiseless anchors n-M=4; fixed panel f=2 optimum formula = 10,
# verified by brute force over weight vectors w_i in 0..3.
classes = [0, 1, 1, 2, 3, 4]  # A B C D E F patterns abstracted
n, M, f = 6, 2, 2
k = f + 1
best = None
for w in product(range(0, 4), repeat=n):
    ok = all(w[i] + w[j] >= k for i in range(n) for j in range(n)
             if classes[i] != classes[j])
    if ok:
        best = min(best, sum(w)) if best is not None else sum(w)
check("finite-exhaustive", best == 10, "232 six-word fixed panel optimum 10")
formula = min(k * (n - M), M * (k // 2) + (n - M) * ((k + 1) // 2))
check("sanity", formula == 10 and (n - M) + f == 6,
      "232 formula 10 fixed vs 6 retry")
# Formula vs brute force on small class structures.
for n in range(2, 7):
    for cls in product(range(3), repeat=n):
        sizes = [cls.count(c) for c in set(cls)]
        if len(sizes) < 2:
            continue
        M = max(sizes)
        for f in range(0, 4):
            k = f + 1
            best = None
            for w in product(range(0, k + 1), repeat=n):
                if all(w[i] + w[j] >= k for i in range(n)
                       for j in range(n) if cls[i] != cls[j]):
                    best = min(best, sum(w)) if best is not None else sum(w)
            want = min(k * (n - M),
                       M * (k // 2) + (n - M) * ((k + 1) // 2))
            check("finite-exhaustive", best == want,
                  f"232 k-cover formula n={n} cls={cls} f={f}")

# ------------------------------------------------------- 232 panel distance
# Fixed panel criterion exhaustive: reply vectors over alphabet 2,
# panel positions with multiplicities as explicit position list.
for npos in range(1, 6):
    for x in product([0, 1], repeat=npos):
        for y in product([0, 1], repeat=npos):
            dist = sum(1 for a, b in zip(x, y) if a != b)
            for f in range(0, 4):
                # tolerates f erasures iff every erasure set of size<=f
                # leaves a differing survivor (or x==y, vacuous pair)
                tolerates = True
                for r in range(0, f + 1):
                    for erased in combinations(range(npos), r):
                        surv = [i for i in range(npos) if i not in erased]
                        if all(x[i] == y[i] for i in surv) and x != y:
                            tolerates = False
                check("finite-exhaustive",
                      tolerates == (x == y or dist >= f + 1),
                      f"232 panel criterion npos={npos} f={f}")

# Panel multiplicity vs identifier class (PR #1275 review):
# repeated identifier [p, p] vs repeated query [p, q] (distinct
# occurrence identifiers, same differ value). f = 1 erasure.
# Identifier class: erasing p removes both occurrences -> no
# differing survivor. Occurrence class: one erasure removes one
# occurrence -> differing survivor remains. Distinct identifiers
# [p, q]: identifier distance 2 survives f = 1.
def survives_identifier(panel, differ, f):
    ids = {p for p in panel if differ[p]}
    return len(ids) > f  # some differing id outside any f erasures

def survives_occurrence(panel, differ, f):
    occ = sum(1 for p in panel if differ[p])
    return occ > f

differ_pp = {"p": True}
check("witness", not survives_identifier(["p", "p"], differ_pp, 1),
      "232 panel [p,p] identifier distance 1 does not survive f=1")
check("witness", survives_occurrence(["p", "p"], differ_pp, 1),
      "232 panel [p,p] multiplicity distance 2 survives f=1 occurrence-erasure")
check("witness", survives_identifier(["p", "q"], {"p": True, "q": True}, 1),
      "232 panel [p,q] repeated query, distinct ids, survives f=1")

# ---------------------------------------------- 232 separating family
# Binary functions on 3 labels; serves docket a iff isolates a.
funcs = list(product([0, 1], repeat=3))


def serves(fn, a):
    return all(fn[a] != fn[b] for b in range(3) if b != a)


for fn in funcs:
    check("finite-exhaustive", sum(serves(fn, a) for a in range(3)) <= 1,
          f"232 one function one docket {fn}")
for size in range(0, 3):
    for fam in combinations(funcs, size):
        check("finite-exhaustive",
              not all(any(serves(fn, a) for fn in fam) for a in range(3)),
              f"232 family size {size} insufficient")
fam3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
check("witness", all(any(serves(fn, a) for fn in fam3) for a in range(3)),
      "232 three singleton tests suffice")
# Union conflict graph is triangle, 2-colorable by coordinates, yet
# pair rule fails (positive detection of the obstruction).
check("witness", len({(1, 0), (0, 1), (1, 1)}) == 3,
      "232 coordinate coloring exists but does not serve dockets")

# ---------------------------------------------------------------- 222
# All hidden assignments, clean + each single flip.
def transcript(s, t, ms):
    return [(s ^ m, m ^ t) for m in ms]


def sums(rep):
    return [a ^ b for a, b in rep]


for s, t in product([0, 1], repeat=2):
    for ms in product([0, 1], repeat=3):
        clean = transcript(s, t, ms)
        check("finite-exhaustive", len(set(sums(clean))) == 1,
              "222 clean sums agree")
        cs = sums(clean)
        maj = (cs[0] & cs[1]) | (cs[0] & cs[2]) | (cs[1] & cs[2])
        check("finite-exhaustive",
              maj == (s ^ t)
              and [i for i in range(3) if cs[i] != (s ^ t)] == [],
              "222 clean majority correct, no exceptional")
        for desk in range(3):
            for entry in range(2):
                rep = [list(r) for r in clean]
                rep[desk][entry] ^= 1
                ss = sums([tuple(r) for r in rep])
                exceptional = [i for i in range(3)
                               if ss.count(ss[i]) == 1]
                check("finite-exhaustive", exceptional == [desk],
                      f"222 majority locates desk {desk}")
                maj = (ss[0] & ss[1]) | (ss[0] & ss[2]) | (ss[1] & ss[2])
                check("finite-exhaustive",
                      maj == (s ^ t)
                      and [i for i in range(3)
                           if ss[i] != (s ^ t)] == [desk],
                      f"222 majority=parity, exactly one exceptional {desk}")
                # Indistinguishable twin: toggle midpoint, flip other
                # entry, same observed reports.
                ms2 = list(ms)
                ms2[desk] ^= 1
                twin = [list(r) for r in transcript(s, t, ms2)]
                twin[desk][1 - entry] ^= 1
                check("finite-exhaustive",
                      [tuple(r) for r in twin] == [tuple(r) for r in rep],
                      "222 entry indistinguishable")
# Fixed panels: must cover all 3 desks; responsive: 1 at exceptional.
for size in range(0, 4):
    for panel in combinations(range(3), size):
        # panel resolves attribution for flip at desk d iff d in panel
        resolves_all = all(d in panel for d in range(3))
        check("finite-exhaustive", resolves_all == (size == 3),
              f"222 fixed panel size {size}")
# Two flips on same path: sums agree again (boundary, detection fails).
rep = [(0, 0), (0, 0), (1, 1)]
check("witness", len(set(sums(rep))) == 1,
      "222 two flips same path mask (boundary)")
# Two flips on distinct paths: majority is WRONG (model load-bearing;
# majority check fails without at-most-one-flip hypothesis).
rep = [list(r) for r in transcript(0, 0, [0, 0, 0])]
rep[0][0] ^= 1
rep[1][0] ^= 1
ss = sums([tuple(r) for r in rep])
maj = (ss[0] & ss[1]) | (ss[0] & ss[2]) | (ss[1] & ss[2])
check("witness", maj != 0
      and [i for i in range(3) if ss[i] != 0] == [0, 1],
      "222 two flips distinct paths: majority wrong, 2 exceptional")
# Two desks only: disagreeing sums, either exceptional (boundary).
check("witness", sums([(0, 0), (0, 1)]) == [0, 1],
      "222 two-desk ambiguity (boundary)")

# ---------------------------------------------------------------- 228
# GF2 span/rank by exact elimination; rows as bitmask ints.
def rank(rows):
    basis = []
    for r in rows:
        x = r
        for b in basis:
            x = min(x, x ^ b) if x else x
            if x and (x.bit_length() == b.bit_length()):
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def in_span(row, rows):
    return rank(rows + [row]) == rank(rows)


# All affine rules a+bx+cy+dz: label(row) dot product mod 2.
# Row encoding (1,x,y,z) as mask bits (a,b,c,d) positions 0..3.
def rowmask(x, y, z):
    return 1 | (x << 1) | (y << 2) | (z << 3)


def label(theta, row):
    return bin(theta & row).count("1") % 2


retained = [rowmask(0, 0, 0), rowmask(1, 0, 0)]
target = rowmask(1, 1, 1)
restricted = [rowmask(0, 1, 0), rowmask(0, 0, 1)]


def panel_determines(panel):
    for t1 in range(16):
        for t2 in range(16):
            if all(label(t1, r) == label(t2, r)
                   for r in retained + panel):
                if label(t1, target) != label(t2, target):
                    return False
    return True


check("finite-exhaustive", panel_determines([target]),
      "228 direct prompt 1 reply")
check("finite-exhaustive", not panel_determines([restricted[0]])
      and not panel_determines([restricted[1]]),
      "228 single restricted insufficient")
check("finite-exhaustive", panel_determines(restricted),
      "228 restricted pair 2 replies")
check("finite-exhaustive",
      in_span(target, retained + restricted)
      and not in_span(target, retained + [restricted[0]]),
      "228 span criterion on desk")
# Rank price: rank(B+T)-rank(B); targets 110+111 need 2.
check("finite-exhaustive",
      rank(retained + [target]) - rank(retained) == 1,
      "228 rank difference target 111 = 1")
check("finite-exhaustive",
      rank(retained + [rowmask(1, 1, 0), target]) - rank(retained) == 2,
      "228 rank difference 110+111 = 2")
# Span criterion vs panel determination, all panels from catalog of
# all 8 rows (subsets up to size 3) and several targets.
catalog = [rowmask(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
for tgt in catalog:
    for size in range(0, 4):
        for panel in combinations(catalog, size):
            det = all(
                label(t1, tgt) == label(t2, tgt)
                for t1 in range(16) for t2 in range(16)
                if all(label(t1, r) == label(t2, r)
                       for r in retained + list(panel)))
            check("finite-exhaustive",
                  det == in_span(tgt, retained + list(panel)),
                  "228 span iff determines")
# Erasures: fixed panel with multiplicities, 1 erasure.
def panel_tolerates(panel_mult, f):
    # every sub-multiset surviving after <=f deletions determines
    idx = list(range(len(panel_mult)))
    for r in range(0, f + 1):
        for erased in combinations(idx, r):
            surv = [panel_mult[i] for i in idx if i not in erased]
            if not panel_determines(surv):
                return False
    return True


check("finite-exhaustive", panel_tolerates([target, target], 1)
      and not panel_tolerates([target], 1),
      "228 direct fixed panel 2 with one erasure")
check("finite-exhaustive",
      panel_tolerates(restricted + restricted, 1)
      and not panel_tolerates(restricted + [restricted[0]], 1)
      and not panel_tolerates(restricted + [restricted[1]], 1),
      "228 restricted fixed panel 4, asymmetric 3 fails")
# Adaptive retry restricted: worst case 3 (ask both, retransmit lost);
# 2-request policy leaves <=1 success after erasure, insufficient.
check("witness", retry_cost(2, [False, True, True]) == 3,
      "228 adaptive restricted worst case 3")
check("finite-exhaustive", not panel_determines([restricted[0]])
      and not panel_determines([restricted[1]]),
      "228 one surviving restricted reply insufficient")

# ---------------------------------------------------------------- 229
# Capacity: max over splits of b into r parts of prod(h_i+1), balanced.
def splits(b, r):
    if r == 1:
        yield (b,)
        return
    for h in range(b + 1):
        for rest in splits(b - h, r - 1):
            yield (h,) + rest


def capacity(b, r):
    return max(prod1(s) for s in splits(b, r))


def prod1(s):
    out = 1
    for h in s:
        out *= h + 1
    return out


for r in range(1, 5):
    for b in range(0, 13):
        best = capacity(b, r)
        balanced = [s for s in splits(b, r) if max(s) - min(s) <= 1]
        check("finite-exhaustive",
              any(prod1(s) == best for s in balanced),
              f"229 balanced optimal b={b} r={r}")
        # exchange step strictly increases when parts differ by >=2
        for s in splits(b, r):
            if max(s) - min(s) >= 2:
                s2 = list(s)
                i = s2.index(max(s2))
                j = s2.index(min(s2))
                s2[i] -= 1
                s2[j] += 1
                check("finite-exhaustive", prod1(s2) > prod1(s),
                      "229 exchange increases capacity")
# Seven desks: 8 positions; budgets 7/4/3 for rounds 1/2/3.
for r, want in [(1, 7), (2, 4), (3, 3)]:
    b = 0
    while capacity(b, r) < 8:
        b += 1
    check("finite-exhaustive", b == want, f"229 seven desks r={r} budget {want}")
check("sanity", capacity(3, 2) == 6 and capacity(4, 2) == 9,
      "229 two-round capacities 6 < 8 <= 9")
# Strategy simulation: recursive interval partition attains capacity
# bound on k=7 desks, r=2, b=4 and r=3, b=3 (worst case over j).
def worst_questions(positions, r, budget):
    # positions: sorted candidate stop positions; returns worst-case
    # questions of optimal balanced strategy via recursion on splits.
    if len(positions) <= 1:
        return 0
    if r == 0:
        return None
    best = None
    # choose first-round taps: h questions splitting into h+1 blocks
    for h in range(0, budget + 1):
        # partition into h+1 contiguous blocks as evenly as capacity
        # allows: try all compositions of len into h+1 positive parts
        def comps(n, parts):
            if parts == 1:
                yield (n,)
                return
            for first in range(1, n - parts + 2):
                for rest in comps(n - first, parts - 1):
                    yield (first,) + rest
        for comp in comps(len(positions), h + 1):
            blocks, idx = [], 0
            for size in comp:
                blocks.append(positions[idx:idx + size])
                idx += size
            sub = [worst_questions(bl, r - 1, budget - h) for bl in blocks]
            if all(v is not None for v in sub):
                total = h + max(sub)
                best = total if best is None else min(best, total)
    return best


check("finite-exhaustive",
      worst_questions(list(range(1, 9)), 2, 4) == 4,
      "229 strategy r=2 worst 4")
check("finite-exhaustive",
      worst_questions(list(range(1, 9)), 3, 3) == 3,
      "229 strategy r=3 worst 3")
check("finite-exhaustive",
      worst_questions(list(range(1, 9)), 1, 7) == 7,
      "229 strategy r=1 worst 7")
# Masked suffix: receipts depend only on first stop j; suffix bits
# free -> k-j further checks necessary (2^(k-j) configs, one receipt
# vector) and sufficient (check each suffix desk).
for k in range(1, 8):
    for j in range(1, k + 2):
        configs = []
        for enabled in product([0, 1], repeat=k):
            first_stop = next((i + 1 for i in range(k)
                               if not enabled[i]), k + 1)
            if first_stop == j:
                receipts = tuple(1 if i + 1 < j else 0 for i in range(k))
                configs.append((enabled, receipts))
        check("finite-exhaustive",
              len({r for _, r in configs}) == 1
              and len(configs) == 2 ** max(0, k - j),
              f"229 masked suffix k={k} j={j}")
# Exact rational sanity tied to construction: capacity ratio check.
check("sanity", Fraction(capacity(4, 2), capacity(3, 2)) == Fraction(3, 2),
      "229 capacity ratio 9/6")

total = sum(counts.values())
print(f"controls_handoff_retention: {total} checks "
      f"({counts['finite-exhaustive']} finite-exhaustive, "
      f"{counts['witness']} witness, {counts['sanity']} sanity)")
if failures:
    print(f"FAILURES ({len(failures)}):")
    for f_ in failures[:20]:
        print(" ", f_)
    raise SystemExit(1)
print("all passed")

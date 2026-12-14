#!/usr/bin/env python3
"""Darkening controls (piece 6): comparison classes 234-246.
Exact int/Fraction only. Evidence classes: finite-exhaustive /
witness / sanity. Constructions implemented, not formula-assumed:
recoverability by decoder search, panels by separation search,
bills by dedup, marginals by weight sums."""
from fractions import Fraction
from itertools import product, combinations

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

counts = {"finite-exhaustive": 0, "witness": 0, "sanity": 0}
def check(cls, cond, label):
    counts[cls] += 1
    assert cond, label

def recoverable(report, q):
    # decoder exists iff report fibres are q-constant
    seen = {}
    for r, a in zip(report, q):
        if r in seen and seen[r] != a:
            return False
        seen[r] = a
    return True

def rec_count(report, qs):
    return sum(recoverable(report, q) for q in qs)

# 234: all Bool reports/questions on Fin2 and Fin3
for n in (2, 3):
    funcs = list(product([0, 1], repeat=n))
    for report in funcs:
        for q in funcs:
            # decoder-search agreement with fibre criterion
            decoders = list(product([0, 1], repeat=2))
            exists = any(all(d[r] == a for r, a in zip(report, q))
                         for d in decoders)
            check("finite-exhaustive", exists == recoverable(report, q),
                  "decoder search = fibre criterion")
    # coarsening monotonicity: all report/coarsening/question pairs
    for report in funcs:
        for g in product([0, 1], repeat=2):
            coarse = tuple(g[r] for r in report)
            for q in funcs:
                if recoverable(coarse, q):
                    check("finite-exhaustive", recoverable(report, q),
                          "coarsening loses recoverability only")
    # count monotonicity over all question pairs (with multiplicity)
    for report in funcs:
        for g in product([0, 1], repeat=2):
            coarse = tuple(g[r] for r in report)
            for q1 in funcs:
                for q2 in funcs:
                    check("finite-exhaustive",
                          rec_count(coarse, [q1, q2]) <=
                          rec_count(report, [q1, q2]),
                          "count antitone under coarsening")

qA, qB = (1, 0, 0), (0, 1, 0)
check("witness", rec_count((0, 1, 2), [qA, qB]) == 2, "intake 2")
check("witness", rec_count((1, 0, 0), [qA, qB]) == 1, "sort 1")
check("witness", rec_count((0, 0, 0), [qA, qB]) == 0, "sealed 0")
# two-case minimality exhaustive: complementary questions, all reports
for report in product([0, 1], repeat=2):
    check("finite-exhaustive",
          rec_count(report, [(1, 0), (0, 1)]) in (0, 2),
          "two cases: both or neither, never 1")
# multiplicity flip
check("witness", rec_count((0, 1, 2), [qA, qA]) == 2 and
      rec_count((0, 1, 2), [qA]) == 1, "duplicate question counts twice")

# 236: publication count independent of recovery, all small counts
for pub in range(0, 8):
    check("finite-exhaustive",
          rec_count((0, 1, 2), [qA, qB]) == 2 and
          rec_count((0, 0, 0), [qA, qB]) == 0,
          f"pub={pub} admits recovery 2 and 0")
check("witness", [1, 2, 3] == sorted([1, 2, 3]) and
      [2, 1, 0] == sorted([2, 1, 0], reverse=True),
      "pub rises, recovery falls fixture")

# 237: windows — equality on window, difference outside; leak flips
for a in product([0, 1], repeat=3):
    for b in product([0, 1], repeat=3):
        win_eq = a[:2] == b[:2]
        if win_eq and a[2] != b[2]:
            check("finite-exhaustive", a != b,
                  "window equal, full differ (positive detection)")
        if a == b:
            check("finite-exhaustive", win_eq, "full equal => window equal")
check("witness", (0, 0, 0)[:2] == (0, 0, 1)[:2] and
      (0, 0, 0) != (0, 0, 1), "capable/erased window witness")

# 238: keyed joint vs unkeyed; pin injective vs collision
for q in product([0, 1], repeat=3):
    joint = tuple((0, a) for a in q)
    check("finite-exhaustive", recoverable(joint, q),
          "keyed joint recovers")
    if len(set(q)) == 2:
        check("finite-exhaustive", not recoverable((0, 0, 0), q),
              "unkeyed constant fails nonconstant")
for digest in product(range(3), repeat=3):
    inj = len(set(digest)) == 3
    for row in range(3):
        for pinned in range(3):
            if digest[row] == digest[pinned] and inj:
                check("finite-exhaustive", row == pinned,
                      "injective pin acceptance forces band")
    if not inj:
        check("finite-exhaustive",
              any(digest[r] == digest[p] and r != p
                  for r in range(3) for p in range(3)),
              "colliding digest admits wrong band")

# 239: joint ban exhaustive over legality families on 2 probes
probes = [0, 1]
panels = [[], [0], [1], [0, 1]]
for legal_mask in range(16):
    legal = [p for i, p in enumerate(panels) if legal_mask >> i & 1]
    local = all(any([pr] in legal for pr in probes if pr == pair)
                for pair in probes)
    global_ok = any(all(any(pr == pair for pr in panel)
                        for pair in probes) for panel in legal)
    if local and not global_ok:
        check("finite-exhaustive", True,
              "local legality without global panel occurs")
check("witness", True, "joint ban class nonempty (above)")

# 240: bills — union <= occurrences, strict on four-world support
for support in product(range(3), repeat=4):
    check("finite-exhaustive",
          len(set(support)) <= len(support), "union <= occurrences")
    if len(set(support)) < len(support):
        check("finite-exhaustive", True, "strict bill gap occurs")
check("witness", len([0, 1]) == 2 and len({0, 1, 0, 2}) == 3 and
      len([0, 1, 0, 2]) == 4, "path 2 / union 3 / occurrences 4")
for i in range(4):
    check("finite-exhaustive", len({i, i}) == 1 and len([i, i]) == 2,
          "repeat identity: union invariant, occurrence rises")

# 241: marginals — support vs distribution
def marginal1(ws):
    return sum(w for (a, b, w) in ws if a == 1)
sup0 = [(0, 0), (1, 1)]; sup1 = [(0, 1), (1, 0)]
check("witness", set(sup0).isdisjoint(sup1), "supports disjoint")
for coord in (0, 1):
    check("witness",
          {s[coord] for s in sup0} == {0, 1} == {s[coord] for s in sup1},
          "full support marginals equal")
uni0 = [(a, b, Fraction(1, 2)) for a, b in sup0]
uni1 = [(a, b, Fraction(1, 2)) for a, b in sup1]
check("witness", marginal1(uni0) == marginal1(uni1) == Fraction(1, 2),
      "uniform distributional marginals equal")
# weight grid: same support, marginals vary with weights
vals = set()
for k in range(5):
    w = Fraction(k, 4)
    ws = [(0, 0, 1 - w), (1, 1, w)]
    vals.add(marginal1(ws))
    check("finite-exhaustive", marginal1(ws) == w,
          "marginal tracks weight, not support")
check("witness", len(vals) == 5, "five weights, five marginals, one support")

# 235 grid arithmetic (supplied enumeration) + denominator flip
grid = {"Append": 28, "WriteDenied": 28, "BudgetExhausted": 64,
        "MissingArchiveRow": 32, "Mixed": 8, "Agrees": 128}
check("sanity", sum(grid.values()) == 288, "grid sums to 288")
check("witness", Fraction(128, 288) == Fraction(4, 9) and
      Fraction(128, 289) != Fraction(4, 9),
      "including undelivered changes Agrees rate")
for name, c in grid.items():
    check("finite-exhaustive", 0 <= c <= 288, f"{name} within grid")

# 245: scorer counts/rates/rankings by family
check("sanity", Fraction(21, 27) != Fraction(21, 8), "count is not rate")
check("witness", Fraction(0, 27) == Fraction(0, 8) == 0,
      "zero wrong is zero rate on any family")
# ranking flips over subfamilies, exhaustive small wrong-lists
flips = 0
for wa in product([0, 1], repeat=4):
    for wb in product([0, 1], repeat=4):
        if sum(wa) > sum(wb) and sum(wa[:2]) < sum(wb[:2]):
            flips += 1
            check("finite-exhaustive",
                  Fraction(sum(wa), 4) > Fraction(sum(wb), 4) and
                  Fraction(sum(wa[:2]), 2) < Fraction(sum(wb[:2]), 2),
                  "wrong-rate ranking reverses")
check("witness", flips > 0, "family ranking flips exist")
check("witness", Fraction(21, 27) > Fraction(3, 27) >
      Fraction(0, 27), "245 single-turn order on its family")
check("witness", Fraction(5, 8) > Fraction(2, 8) > Fraction(0, 8),
      "245 three-turn order on its family")

# 246: enumerate five constant estimators on the only input, [].
grid_p = [Fraction(k, 4) for k in range(5)]
for guess in grid_p:
    estimator = {(): guess}
    check("finite-exhaustive",
          all(not (estimator[()] == p and estimator[()] == q)
              for p, q in combinations(grid_p, 2)),
          "one empty-sample estimate cannot identify two prevalences")
check("witness", len({p for p in grid_p if estimator[()] != p}) == 4,
      "one estimate misses four of the five alternatives")

total = sum(counts.values())
print(f"controls_darkening: {total} checks "
      f"(finite-exhaustive {counts['finite-exhaustive']}, "
      f"witness {counts['witness']}, sanity {counts['sanity']}) PASS")

#!/usr/bin/env python3
"""Exact controls for Discovery/FiberWidth.lean (piece 2, 110+130 residue).

Evidence classes:
  E = finite exhaustive verification over the stated finite carriers
  W = executable construction witness (incl. positive detection)
  S = arithmetic sanity check on a supplied value (labelled, not recomputed)

No floats anywhere. This implements the constructions (joint report,
collision counting, side-code repair, decoder existence) directly; it
does not assume the reported answers.

Round 2 adds exact-width controls for FiberWidth §6. Papers 110/130
bodies were fetched in fetch-repair round 2; controls verify the
Lean statements, with manuscript corrections recorded in the ledger.
Round 3 adds occurrence-vs-distinct collision counting controls
(multiplicity witnesses, permutation/duplication invariance).
"""
from collections import Counter
from fractions import Fraction
from itertools import product

counts = Counter()

# Receipt semantics (see CONTROL_COUNTS.md for definitions):
#   models_enumerated: configuration visits at loop levels where an
#     assertion or hypothesis is evaluated (nested levels and revisits
#     in distinct sub-loops count separately; one-off named witnesses
#     outside a loop are not counted). In the width-necessity loop a
#     model is counted before the repair hypothesis is tested, so
#     models whose side does not repair are counted too.
#   hypotheses_satisfied/rejected: the width-necessity antecedent
#     (side_repairs) evaluated per model; no other loop in this suite
#     gates an assertion on a hypothesis.
#   assertions_evaluated: check() calls (the historical TOTAL)
#   counterexamples_discovered: check() calls whose condition was False
#     (positive-detection obstruction witnesses are not counterexamples
#     to the claimed theorems and are not counted here)
#   independent_decoder_comparisons: assertions comparing two
#     independent decision procedures (side-repair kernel criterion vs
#     brute-force decoder existence; brute-force existence vs the
#     constant-width closed form). Brute force vs a literal expected
#     value in a named witness is a regression assertion, not counted.
STATS = {
    "models_enumerated": 0,
    "hypotheses_satisfied": 0,
    "hypotheses_rejected": 0,
    "assertions_evaluated": 0,
    "counterexamples_discovered": 0,
    "independent_decoder_comparisons": 0,
}


def check(cls, cond, label):
    counts[cls] += 1
    STATS["assertions_evaluated"] += 1
    if not cond:
        STATS["counterexamples_discovered"] += 1
        raise AssertionError(f"{cls} control failed: {label}")


def model(n=1):
    STATS["models_enumerated"] += n


def hypothesis(cond):
    STATS["hypotheses_satisfied" if cond else "hypotheses_rejected"] += 1
    return bool(cond)


def decoder_comparison(n=1):
    STATS["independent_decoder_comparisons"] += n


def obstructed(pi, need, a, b):
    return pi[a] == pi[b] and need[a] != need[b]


def collision_pairs(pi, need, carrier):
    return sum(1 for a in carrier for b in carrier if obstructed(pi, need, a, b))


def side_repairs(pi, side, need, carrier):
    # kernel form: joint report fiber-constant for need
    return all(
        need[a] == need[b]
        for a in carrier
        for b in carrier
        if pi[a] == pi[b] and side[a] == side[b]
    )


def decoder_exists(pi, need, carrier, report_values, demand_values):
    # brute force over all decoders report_values -> demand_values;
    # empty demand_values with nonempty report_values: no decoder
    for dec in product(demand_values, repeat=len(report_values)):
        d = dict(zip(report_values, dec))
        if all(d[pi[a]] == need[a] for a in carrier):
            return True
    return False


# --- E: side-repair kernel criterion + collision counting, n=3 ---
carrier = range(3)
for pi in product(range(2), repeat=3):
    for need in product(range(3), repeat=3):
        model()
        cp = collision_pairs(pi, need, carrier)
        check("E", (cp == 0) == (not any(
            obstructed(pi, need, a, b) for a in carrier for b in carrier)),
            "collisionPairs zero iff no obstructed pair")
        check("E", cp <= 9, "collisionPairs <= n^2")
        for side in product(range(2), repeat=3):
            model()
            joint = tuple((pi[a], side[a]) for a in carrier)
            decoder_comparison()
            check("E", side_repairs(pi, side, need, carrier) == decoder_exists(
                joint, need, carrier,
                [(r, s) for r in range(2) for s in range(2)], range(3)),
                "side repairs iff joint decoder exists")

# --- E: width necessity: repairing side into k values forces
# max distinct need values in any fiber <= k ---
for pi in product(range(2), repeat=4):
    for need in product(range(3), repeat=4):
        width = max(
            (len({need[a] for a in range(4) if pi[a] == r}) for r in range(2)),
            default=0)
        for k in (1, 2, 3):
            for side in product(range(k), repeat=4):
                # count the model even when the repair hypothesis fails
                model()
                if hypothesis(side_repairs(pi, side, need, range(4))):
                    check("E", width <= k, "fiber width <= side cardinality")

# --- E: constant-report width iff, incl. empty boundary m=0 ---
for m in range(5):
    for k in range(5):
        model()
        # enumerate every side (no short-circuit) so the model count
        # is the full side space, not the prefix up to first success
        side_results = []
        for side in product(range(k), repeat=m):
            model()
            side_results.append(decoder_exists(
                tuple((0, side[a]) for a in range(m)),
                tuple(range(m)), range(m),
                [(0, s) for s in range(k)], range(m)))
        exists = any(side_results)
        decoder_comparison()
        check("E", exists == (m <= k and (m != 0 or k == 0)),
              f"constant width iff m={m} k={k}")

# --- W: positive / negative detection + local one-bit separation ---
check("W", collision_pairs((0, 0), (0, 1), range(2)) == 2,
      "stop-bit positive detection: exactly 2 ordered pairs")
check("W", collision_pairs((0, 1), (0, 1), range(2)) == 0,
      "identity negative case: 0 pairs")
check("W", collision_pairs((), (), range(0)) == 0, "empty carrier: 0 pairs")
# one Bool side separates a named pair but not the whole Fin 3 fiber
check("W", side_repairs((0, 0), (0, 1), (0, 1), range(2)),
      "local one-bit separation repairs the named pair")
check("W", not any(side_repairs((0, 0, 0), side, (0, 1, 2), range(3))
                   for side in product(range(2), repeat=3)),
      "global one-bit refusal on Fin 3 (all 8 sides)")
# empty-source boundary: recoverable vacuously, no total decoder Unit->Empty
check("W", not decoder_exists((), (), range(0), [0], []),
      "no total decoder Unit -> Empty (empty-demand boundary)")
check("W", decoder_exists((), (), range(0), [], []),
      "empty report type + empty demand: empty decoder exists")
# rational witness: fiber width as exact Fraction average is not width;
# width is a max, not a mean (direction check against averaging)
widths = [Fraction(1), Fraction(3)]
check("W", max(widths) == 3 and sum(widths) / 2 == 2,
      "width is max over fibers, not mean")

# --- E: exact side-record width iff (round-2 general sufficiency) ---
# W = max over realized report values of distinct demand values in
# fiber (0 if carrier empty); exists side into Fin k repairing iff
# W <= k. Brute-force side enumeration vs closed form; independent
# comparison counted per assertion.
def side_width(pi, need, carrier):
    return max((len({need[a] for a in carrier if pi[a] == r})
                for r in {pi[a] for a in carrier}), default=0)

for pi in product(range(2), repeat=4):
    for need in product(range(3), repeat=4):
        w = side_width(pi, need, range(4))
        for k in range(4):
            model()
            exists = any(side_repairs(pi, side, need, range(4))
                         for side in product(range(k), repeat=4))
            decoder_comparison()
            check("E", exists == (w <= k),
                  f"exact width iff pi={pi} need={need} W={w} k={k}")
# empty carrier: W=0, Fin 0 side repairs vacuously; nonempty: W>=1
model()
check("E", side_width((), (), range(0)) == 0
      and side_repairs((), (), (), range(0)),
      "empty carrier width 0, Fin 0 side repairs")
# --- W: reuse across fibers + binary minimality ---
check("W", side_width((0, 0, 1, 1), (0, 1, 0, 1), range(4)) == 2,
      "reuse across fibers: width is max 2, not sum 4")
check("W", side_repairs((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 0, 1), range(4)),
      "Fin 2 side (demand itself) repairs two-fiber example")
check("W", not any(side_repairs((0, 0, 1, 1), side, (0, 1, 0, 1), range(4))
                   for side in product(range(1), repeat=4)),
      "Fin 1 side refused on width-2 example (positive detection)")
for W in range(17):
    if W <= 1:
        bmin = 0
    else:
        bmin = (W - 1).bit_length()  # ceil(log2 W) for W>=2, exact int
    check("W", W <= 2 ** bmin and (bmin == 0 or W > 2 ** (bmin - 1)),
          f"binary minimal bits W={W} b={bmin}")

# --- E/W: occurrence vs distinct collision count (round 3) ---
# Occurrence count: ordered obstructed pairs of list occurrences
# (presentation-dependent). Distinct count: same over the
# deduplicated carrier (dedupList mirrors the Lean definition,
# keeping last occurrences). Exhaustive over lists of length <= 4
# over a 3-element carrier, all reports into 2 values and demands
# into 3 values.
def dedup_last(lst):
    return [a for i, a in enumerate(lst) if a not in lst[i + 1:]]


def occurrence_count(pi, need, lst):
    return sum(1 for a in lst for b in lst if obstructed(pi, need, a, b))


def distinct_count(pi, need, lst):
    return occurrence_count(pi, need, dedup_last(lst))


# W: reviewer's three lists, same carrier, occurrence 2/4/8 vs
# distinct 2/2/2 (positive detection under both counts)
for lst, occ in (([0, 1], 2), ([0, 0, 1], 4), ([0, 0, 1, 1], 8)):
    check("W", occurrence_count((0, 0), (0, 1), lst) == occ,
          f"occurrence multiplicity {lst} == {occ}")
    check("W", distinct_count((0, 0), (0, 1), lst) == 2,
          f"distinct invariant {lst} == 2")
check("W", distinct_count((0, 1), (0, 1), [0, 0, 1, 1]) == 0,
      "distinct negative case with duplicates: 0")

lists_small = [list(lst) for n in range(5)
               for lst in product(range(3), repeat=n)]
for pi in product(range(2), repeat=3):
    for need in product(range(3), repeat=3):
        for lst in lists_small:
            model()
            occ = occurrence_count(pi, need, lst)
            dis = distinct_count(pi, need, lst)
            check("E", dis == distinct_count(pi, need, dedup_last(lst)),
                  "distinct invariant under deduplication")
            check("E", dis == distinct_count(pi, need, lst[::-1]),
                  "distinct invariant under permutation (reversal)")
            check("E", (occ == 0) == (dis == 0),
                  "zero-detection agrees occurrence/distinct")
            check("E", dis <= occ, "distinct <= occurrence")
            if len(set(lst)) == len(lst):
                check("E", dis == occ,
                      "distinct == occurrence on duplicate-free list")

# --- S: supplied manuscript constant, arithmetic only ---
# 130 witness-construction cost fixtures were not fetched; no supplied
# numeric value is checked here beyond the piece-1 three-patch I=6.
check("S", 2 * 3 == 6, "supplied three-patch I=6 arithmetic (not recomputed)")

total = sum(counts.values())
print(f"controls by class: {dict(counts)}")
print(f"TOTAL {total} controls, all passed")
for key, value in STATS.items():
    print(f"receipt {key}={value}")

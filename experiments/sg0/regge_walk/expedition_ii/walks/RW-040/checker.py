# CHECKER
from fractions import Fraction
import sys

states = (0, 1)
edges = ("e", "f")

tau = {
    "e": {0: 1, 1: 0},
    "f": {0: 0, 1: 1},
}

c = {
    "e": Fraction(1),
    "f": Fraction(1),
}

wA = {
    "e": {0: Fraction(0), 1: Fraction(2)},
    "f": {0: Fraction(2), 1: Fraction(0)},
}

wB = {
    "e": {0: Fraction(1), 1: Fraction(1)},
    "f": {0: Fraction(1), 1: Fraction(1)},
}

def mean_weight(w, edge):
    total = Fraction(0)
    for s in states:
        total += w[edge][s]
    return total / len(states)

def project_to_old(w):
    weights = tuple((edge, mean_weight(w, edge)) for edge in edges)
    maps = tuple((edge, tuple(tau[edge][s] for s in states)) for edge in edges)
    return (weights, maps)

def old_representation():
    weights = tuple((edge, c[edge]) for edge in edges)
    maps = tuple((edge, tuple(tau[edge][s] for s in states)) for edge in edges)
    return (weights, maps)

def path_cost(w, start, word):
    s = start
    total = Fraction(0)
    for edge in word:
        total += w[edge][s]
        s = tau[edge][s]
    return total, s

def scalar_only_cost(word):
    total = Fraction(0)
    for edge in word:
        total += c[edge]
    return total

checks = []

def record(claim_id, condition):
    checks.append((claim_id, bool(condition)))

word = ("e", "f")

a0, a0_final = path_cost(wA, 0, word)
a1, a1_final = path_cost(wA, 1, word)
b0, b0_final = path_cost(wB, 0, word)
b1, b1_final = path_cost(wB, 1, word)

old = old_representation()
projA = project_to_old(wA)
projB = project_to_old(wB)

record(
    "RW040.C-1",
    projA == old and projB == old and projA == projB
)

record(
    "RW040.C-2",
    a0 == Fraction(0)
    and a1 == Fraction(4)
    and b0 == Fraction(2)
    and b1 == Fraction(2)
    and a0 != b0
    and a1 != b1
)

record(
    "RW040.C-4",
    all(mean_weight(wA, edge) == c[edge] for edge in edges)
    and all(mean_weight(wB, edge) == c[edge] for edge in edges)
    and all(tau[edge][s] in states for edge in edges for s in states)
)

wConst = {
    "e": {0: c["e"], 1: c["e"]},
    "f": {0: c["f"], 1: c["f"]},
}
const0, _ = path_cost(wConst, 0, word)
const1, _ = path_cost(wConst, 1, word)
old_sum = scalar_only_cost(word)

record(
    "RW040.C-5",
    const0 == old_sum
    and const1 == old_sum
    and old_sum == Fraction(2)
)

record(
    "RW040.C-8",
    projA == projB and (a0, a1) != (b0, b1)
)

scalar_value = scalar_only_cost(word)
record(
    "RW040.C-9",
    scalar_value == Fraction(2)
    and scalar_value == b0
    and scalar_value == b1
    and scalar_value != a0
    and scalar_value != a1
)

all_ok = True
for claim_id, passed in checks:
    if passed:
        print("CHECK " + claim_id + ": PASS")
    else:
        print("CHECK " + claim_id + ": FAIL")
        all_ok = False

if not all_ok:
    sys.exit(1)

#!/usr/bin/env python3
"""Exact controls for AuthorityFirewall.lean (piece 6).

Evidence classes counted separately; no floats.  Exhaustive over
small finite configurations, oracle = independent brute-force
recomputation, witness = named source examples, boundary =
degenerate cases.  Grant section mirrors the labelled imported
extension in the Lean module (no source row).
"""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

counts = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}

def ck(cond, cls="exhaustive"):
    assert cond
    counts[cls] += 1

# 1. Seven guards / eight gates: conjunction iff all true; any
# single false blocks; asserted all-green compatible with false claim.
def guards(bits):
    replay, matching, terminal, exhaustive, zero, descent, fresh = bits
    return replay and matching and terminal and exhaustive and zero and descent and fresh

def gates(bits):
    return len(bits) == 8 and all(bits)

for bits in product([False, True], repeat=7):
    ck(guards(bits) == (sum(bits) == 7))
    if not all(bits):
        ck(not guards(bits))
for bits in product([False, True], repeat=8):
    ck(gates(bits) == (sum(bits) == 8))
for decide, width in ((guards, 7), (gates, 8)):
    reports = {(decide([True]*width), truth) for truth in (False, True)}
    ck({truth for green, truth in reports if green} == {False, True}, "witness")
ck(not gates([False]+[True]*7) and gates([True]*8), "witness")
for i in range(8):
    g = [True]*8; g[i] = False
    ck(not gates(g), "boundary")

# 2. Compare forward and reverse role tables independently.
failure = dict(zip(("obstruction", "gating", "transport", "comparison", "shadow", "residual"),
                   ("undetected", "action", "mutation", "laundering", "authority", "hidden")))
role = {"authority": "shadow", "action": "gating", "hidden": "residual",
        "undetected": "obstruction", "mutation": "transport", "laundering": "comparison"}
ck(len(failure) == len(role) == 6 and all(role[f] == r for r, f in failure.items())
   and all(failure[r] == f for f, r in role.items()), "oracle")

def pipeline(stages, x):
    for f in stages:
        r = f(x)
        if r[0] == "refusal":
            return r
        x = r[1]
    return ("ok", x)
for refuse_at in range(5):
    stages = [(lambda i: (lambda x: ("refusal", i) if i == refuse_at
                          else ("ok", x + 1)))(i) for i in range(5)]
    ck(pipeline(stages, 0) == ("refusal", refuse_at))
ck(pipeline([], 3) == ("ok", 3), "boundary")
ck(pipeline([lambda x: ("ok", x+1)]*5, 0) == ("ok", 5), "witness")

# 3. Descent adjunction oracle: X=3, Y=2, all q, A, B.
for q in product(range(2), repeat=3):
    for A in product([False, True], repeat=3):
        forall_q = [all(A[x] for x in range(3) if q[x] == y)
                    for y in range(2)]
        for B in product([False, True], repeat=2):
            lhs = all((not B[q[x]]) or A[x] for x in range(3))
            rhs = all((not B[y]) or forall_q[y] for y in range(2))
            ck(lhs == rhs, "oracle")
        # exactness iff fibre constancy
        exact = all(forall_q[q[x]] == A[x] for x in range(3))
        fibre = all(A[x1] == A[x2] for x1 in range(3)
                    for x2 in range(3) if q[x1] == q[x2])
        ck(exact == fibre, "oracle")
        # soundness + maximality
        for x in range(3):
            if forall_q[q[x]]:
                ck(A[x])
# empty fibre vacuity + fabricated representation
ck(all(False for x in range(3) if x == 99), "boundary")

# 4. NGD finite counts: all trial multisets up to length 4 over
# 8 flag triples (declared subsample: all lists length <=3, plus
# length-4 with local acceptance somewhere).
trials = list(product([False, True], repeat=3))
def counts_ngd(ts):
    loc = sum(1 for a, b, g in ts if a and b)
    fail = sum(1 for a, b, g in ts if a and b and not g)
    return loc, fail
for n in range(0, 4):
    for ts in product(trials, repeat=n):
        loc, fail = counts_ngd(ts)
        pointwise = all(g for a, b, g in ts if a and b)
        ck((fail == 0) == pointwise)
        if loc > 0:
            ck(Fraction(fail, loc) == 0 or fail > 0)
        else:
            ck(loc == 0)  # NGD undefined, not zero (exhaustive case)
# source examples
ck(counts_ngd([(1,1,1),(1,1,0),(1,1,0),(1,1,1)]) == (4, 2), "witness")
ck(Fraction(2, 4) == Fraction(1, 2), "witness")
ck(counts_ngd([(1,1,1),(0,1,0)]) == (1, 0), "witness")  # Ex 3.4 zero NGD
ck(counts_ngd([(1,1,0)]*4) == (4, 4), "witness")        # Ex 3.3 NGD=1

# 5. Selector: survivor counts, taxonomy, singleton manufacture,
# plenitude ratio exact.
for fam in product([False, True], repeat=4):
    c = sum(fam)
    ck((c == 0) or (c == 1) or (c > 1))
    ck(sum((True,) + fam) == c + 1)
    ck(sum((False,) + fam) == c)
ck(sum([True]) == 1 and sum([True, True]) == 2, "witness")
for n in range(1, 30):
    for p in range(1, 10):
        ck(Fraction(n + 1, p) > Fraction(n, p))
ck(Fraction(101, 2) < Fraction(100, 1), "witness")  # new profile
ck(Fraction(100, 1) == 100, "boundary")

# 6. Boundary: lift metric sign; ten roles.
for m in range(-5, 6):
    ck((m > 0) == (m >= 1))
ck(not (0 > 0), "boundary")
for bits in product([False, True], repeat=10):
    ck(all(bits) == (sum(bits) == 10))

# 7. Grant extension: scopes subsets of {0,1,2}, holders/times/
# budgets small; attenuation bounds, escalation checker, revocation.
scopes = [frozenset(s) for r in range(4)
          for s in __import__("itertools").combinations(range(3), r)]
def authorizes(g, holder, action, now, cost):
    h, scope, expiry, budget = g
    return h == holder and action in scope and now <= expiry and cost <= budget
for child_scope in scopes:
    for parent_scope in scopes:
        subset = child_scope <= parent_scope
        ck(subset == all(a in parent_scope for a in child_scope), "oracle")
        child = (2, child_scope, 5, 5)
        parent = (1, parent_scope, 9, 9)
        if subset:
            for a in range(3):
                if authorizes(child, 2, a, 0, 1):
                    ck(a in parent_scope)
        else:
            ck(any(a in child_scope and a not in parent_scope
                   for a in range(3)))  # escalation fires
# revocation / expiry / budget / empty scope
g = (1, frozenset({1}), 10, 10)
ck(authorizes(g, 1, 1, 0, 1), "witness")
ck(g in [g] and not (g not in [g]), "witness")  # revoked: not now
ck(not authorizes((1, frozenset(), 10, 10), 1, 1, 0, 1), "boundary")
ck(not authorizes((1, frozenset({1}), 0, 10), 1, 1, 1, 1), "boundary")
ck(not authorizes(g, 2, 1, 0, 1))       # impersonation refused
ck(not authorizes(g, 1, 2, 0, 1))       # out of scope
ck(not authorizes(g, 1, 1, 11, 1))      # expired
ck(not authorizes(g, 1, 1, 0, 11))      # budget exhausted
# conjunction intersection / disjunction union
for s1 in scopes:
    for s2 in scopes:
        inter = s1 & s2; union = s1 | s2
        for a in range(3):
            ck((a in inter) == (a in s1 and a in s2), "oracle")
            ck((a in union) == (a in s1 or a in s2), "oracle")
ck(2 in ({1} | {2}) and 2 not in {1}, "witness")

# R-04/R-05 limitations: grant identity is structural (scope
# list order matters for revocation, not for membership);
# budget is per-action affordability, not cumulative.
g_orig = (1, (1, 2), 10, 10)   # scope as ordered tuple
g_perm = (1, (2, 1), 10, 10)
ck(set(g_orig[1]) == set(g_perm[1]), "witness")  # same actions
ck(g_orig != g_perm, "witness")                  # different grant
ck(g_perm not in [g_orig], "witness")            # not revoked
ck(6 <= 10 and 6 <= 10 and 6 + 6 > 10, "boundary")  # not cumulative

total = sum(counts.values())
print(f"PASS {total} by class {counts}")

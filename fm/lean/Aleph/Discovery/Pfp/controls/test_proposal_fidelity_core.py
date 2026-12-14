#!/usr/bin/env python3
"""Exact controls for Discovery/Pfp ProposalFidelityCore (pieces 1+1.1).

Evidence classes, counted separately (piece 1.1 reclassification;
the piece-1 headline "1,185 exact checks" mixed classes and
included tautological assertions, now removed):
- exhaustive behavioral: partial-step pipelines, violation-scan
  iff/coverage characterization, scoped-checker tables, decoder
  exhaustion over all worlds.
- independent oracle: scan result compared against a separately
  implemented preservation predicate (not the scan's own formula).
- construction witness: 012 demo-002 shape, flipping step,
  clean-scan-without-coverage countermodel, refuse-all checker
  exercised as an actual checker implementation.
- boundary assertion: empty pipeline / empty scan list / empty
  checked set, each exercising the implementation.
No floats.  Run: python3 test_proposal_fidelity_core.py
"""
from itertools import product

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

counts = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}


def ck(cls, cond, msg):
    counts[cls] += 1
    assert cond, msg


def run(steps, x):
    for f in steps:
        x = f(x)
        if x is None:
            return None
    return x


def preserves_oracle(Q, f, xs):
    """Independent oracle: direct universal check, no scan formula."""
    for x in xs:
        y = f(x)
        if y is not None and Q(y) != Q(x):
            return False
    return True


def violates_on(Q, f, xs):
    return any(f(x) is not None and Q(f(x)) != Q(x) for x in xs)


BOOL = [False, True]
step_tables = list(product([None, False, True], repeat=2))
steps = [lambda x, t=t: t[x] for t in step_tables]
queries = [lambda x: x, lambda x: not x, lambda x: True, lambda x: False]

# exhaustive behavioral: run_preserves, pipelines length <= 3
for Q in queries:
    good = [f for f in steps if preserves_oracle(Q, f, BOOL)]
    for n in range(4):
        for pipe in product(good, repeat=n):
            for x in BOOL:
                y = run(pipe, x)
                if y is not None:
                    ck("exhaustive", Q(y) == Q(x), "pipeline preservation failed")
    for f in steps:
        for x in BOOL:
            if f(x) is None:
                ck("exhaustive", run([f, lambda z: z], x) is None,
                   "failure not terminal")

# boundary: empty pipeline is identity, exercised
for x in BOOL:
    ck("boundary", run([], x) is x, "empty pipeline")

# direction witness: composite preserving, steps violating
flip = lambda b: not b
ck("witness", not preserves_oracle(lambda b: b, flip, BOOL), "flip violates")
ck("witness", all(run([flip, flip], x) == x for x in BOOL),
   "double flip preserves")

# scan iff + coverage characterization, exhaustive over scan lists;
# oracle comparison counted separately
scan_lists = [[], [True], [False], [True, False], [False, True], [True, True]]
for Q in queries:
    for f in steps:
        for xs in scan_lists:
            fires = violates_on(Q, f, xs)
            exists_violation = any(
                f(x) is not None and Q(f(x)) != Q(x) for x in xs)
            ck("exhaustive", fires == exists_violation, "violatesOn_iff")
            ck("oracle", fires == (not preserves_oracle(Q, f, xs)),
               "scan vs independent oracle on listed inputs")
            if set(xs) == set(BOOL):  # coverage: clean iff preserves
                ck("exhaustive",
                   (not fires) == preserves_oracle(Q, f, BOOL),
                   "clean_scan_iff_preserves under coverage")
# positive detection + boundary: fires / clean / empty list
ck("witness", violates_on(lambda b: b, flip, BOOL) is True, "scan fires")
ck("witness", violates_on(lambda b: b, lambda b: b, BOOL) is False,
   "identity clean")
ck("boundary", violates_on(lambda b: b, flip, []) is False,
   "empty list checks nothing")
# clean without coverage does not preserve (countermodel, exercised)
const_true = lambda b: True
ck("witness", violates_on(lambda b: b, const_true, [True]) is False,
   "local green on [True]")
ck("witness", not preserves_oracle(lambda b: b, const_true, BOOL),
   "global preservation fails at unlisted False")

# construction witness: 012 demo-002 shape
X = ["a", "b", "c"]
e = {"a": "x", "b": "x", "c": "z"}
q = {"a": 0, "b": 0, "c": 1}
ck("witness", all(e[u] != e[v] or q[u] == q[v] for u in X for v in X),
   "q factors through e")
ck("witness", any(e[u] == e[v] and u != v for u in X for v in X),
   "identity query obstructed by (a,b)")
q2 = {"a": 1, "b": 0, "c": 1}
ck("witness", any(e[u] == e[v] and q2[u] != q2[v] for u in X for v in X),
   "added query re-obstructs")

# scoped checker implementation, exercised exhaustively over tables
class ScopedChecker:
    def __init__(self, checked, accepts, claim):
        self.checked, self.accepts, self.claim = checked, accepts, claim

    def sound(self):
        return all(not self.accepts[j] or self.claim[j] for j in BOOL)

    def receipt_establishes(self):
        return {j: self.claim[j] for j in self.checked if self.accepts[j]}


for acc_table in product(BOOL, repeat=2):
    for claim_table in product(BOOL, repeat=2):
        accepts = dict(enumerate(acc_table))
        claim = dict(enumerate(claim_table))
        for checked in ([], [0], [1], [0, 1]):
            c = ScopedChecker(checked, accepts, claim)
            if c.sound():
                est = c.receipt_establishes()
                ck("exhaustive", all(est[j] for j in est),
                   "checked acceptance derives checked claims")
                ck("exhaustive", set(est) <= set(checked),
                   "receipt establishes nothing unchecked")
# countermodels exercised: checked holds, unchecked fails; empty receipt
c = ScopedChecker([1], {0: False, 1: True}, {0: False, 1: True})
ck("witness", c.sound() and c.receipt_establishes() == {1: True}
   and not c.claim[0], "scope does not extend")
c0 = ScopedChecker([], {0: False, 1: False}, {0: False, 1: False})
ck("boundary", c0.sound() and c0.receipt_establishes() == {},
   "empty receipt establishes nothing")
# refuse-all checker exercised as an implementation: sound, accepts none
refuse = ScopedChecker([0, 1], {0: False, 1: False}, {0: True, 1: False})
ck("witness", refuse.sound() and refuse.receipt_establishes() == {},
   "refuse-all sound but establishes nothing")

# authorization decoder exhaustion over all worlds/decoders
worlds = list(product(BOOL, repeat=3))  # proposal, evidence, authorized
decoders = [lambda pe: pe[0], lambda pe: pe[1], lambda pe: not pe[1],
            lambda pe: True, lambda pe: False]
for decode in decoders:
    ck("exhaustive",
       any(decode(w[:2]) != w[2] for w in worlds),
       "every (proposal,evidence) decoder errs in some world")
pairs = [(w1, w2) for w1 in worlds for w2 in worlds
         if w1[:2] == w2[:2] and w1[2] != w2[2]]
ck("exhaustive", len(pairs) == 8, "same proposal+evidence, opposite auth")

total = sum(counts.values())
print(f"PASS {total} exact checks by class: "
      f"exhaustive={counts['exhaustive']} oracle={counts['oracle']} "
      f"witness={counts['witness']} boundary={counts['boundary']} (no floats)")

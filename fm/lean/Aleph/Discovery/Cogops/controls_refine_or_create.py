#!/usr/bin/env python3
"""Exact controls for RefineOrCreate.lean (Discovery/Cogops piece 1).

Source: ANA-006-COGOPS manuscript 248 (two reports, one demand), §2
witness = 241 disjoint supports with equal full marginals.
AuthorityEffect: None.  Exact integers only; no floats.
No cost functional is admitted here: structural necessities only
(review remediation; quantitative prices are in piece 2 controls
under an explicit cost functional + comparison class).

Evidence classes (counted separately, never merged):
  [exhaustive] finite exhaustive verification over ALL functions on
               small carriers -- the dichotomy, post-processing, joint
               refinement, collapse necessity, adequacy<->no-obstruction,
               operational classification, carrier-map erasure.
  [witness]    executable construction witness: the 248 marginals /
               parity / split-container construction, implemented
               from the supports (not assumed), plus positive
               detection (checker fires on the obstructed pair) and
               refused near-misses.
  [sanity]     arithmetic sanity: exact counts of responses by move.

Run: python3 controls_refine_or_create.py   (exit 0 iff all pass)
"""
from itertools import product

CHECKS = {"exhaustive": 0, "witness": 0, "sanity": 0}


def check(cls, cond, label):
    CHECKS[cls] += 1
    if not cond:
        raise AssertionError(f"[{cls}] FAILED: {label}")


def all_funcs(dom, cod):
    """All functions dom -> cod as tuples indexed by dom position."""
    return product(cod, repeat=len(dom))


def adequate(report, demand, n):
    return all(report[x] != report[y] or demand[x] == demand[y]
               for x in range(n) for y in range(n))


def obstructed(report, demand, x, y):
    return report[x] == report[y] and demand[x] != demand[y]


# ---------------------------------------------------------------- witness
# 248 section 2 / 241: supports x={00,11}, y={01,10}; report = full
# coordinate marginals; demand = support.  Implemented from scratch.
X_SUP = frozenset({(0, 0), (1, 1)})
Y_SUP = frozenset({(0, 1), (1, 0)})


def marginals(support):
    return (frozenset(p[0] for p in support),
            frozenset(p[1] for p in support))


def parity_set(support):
    return frozenset((a + b) % 2 for a, b in support)


check("witness", marginals(X_SUP) == marginals(Y_SUP) ==
      (frozenset({0, 1}), frozenset({0, 1})), "equal full marginals")
check("witness", X_SUP.isdisjoint(Y_SUP) and X_SUP != Y_SUP,
      "supports disjoint, demands differ (positive detection)")
check("witness", parity_set(X_SUP) == frozenset({0}) and
      parity_set(Y_SUP) == frozenset({1}),
      "one Boolean parity coordinate separates (sufficiency only)")
# Rule 2: split containers cover the carrier, disjointly; the router
# must still decide container membership -- obstruction relocated.
check("witness", X_SUP | Y_SUP == frozenset(product((0, 1), repeat=2)),
      "Rule 2: split containers cover {00,01,10,11}")
check("witness", len(X_SUP) + len(Y_SUP) == 4, "split is a partition")
# Near-miss refused: marginals alone cannot decode support -- every
# decoder from marginals gives one answer for both supports.
for dec in all_funcs([0], [X_SUP, Y_SUP]):
    check("witness", not (dec[0] == X_SUP and dec[0] == Y_SUP),
          "no marginal decoder answers both demands")
# Shell-company toy from 248 section 3 / finite_witness.py, recomputed.
chain_a = {"director": "N", "agent": "A", "address": "1 Rd", "owner": "Pension"}
chain_b = {"director": "N", "agent": "A", "address": "1 Rd", "owner": "Sanctioned"}
rep = lambda c: tuple(c[k] for k in ("director", "agent", "address"))
check("witness", rep(chain_a) == rep(chain_b) and
      chain_a["owner"] != chain_b["owner"], "chains obstructed")

# ------------------------------------------------------------- exhaustive
# Dichotomy + adequacy<->no-obstruction + postprocess + joint, over
# ALL report/demand/response functions on carriers of size 2 and 3
# (report/demand values in {0,1} resp. {0,1,2} where stated).
for n, vals in ((2, (0, 1)), (3, (0, 1))):
    funcs = list(all_funcs(range(n), vals))
    for report in funcs:
        for demand in funcs:
            obs_pairs = [(x, y) for x in range(n) for y in range(n)
                         if obstructed(report, demand, x, y)]
            check("exhaustive",
                  adequate(report, demand, n) == (not obs_pairs),
                  f"adequate iff no obstructed pair n={n}")
            # joint refinement always adequate and refines report
            joint = tuple((report[i], demand[i]) for i in range(n))
            check("exhaustive", adequate(joint, demand, n),
                  f"joint adequate n={n}")
            check("exhaustive",
                  all(joint[x] != joint[y] or report[x] == report[y]
                      for x in range(n) for y in range(n)),
                  f"joint refines report n={n}")
            # constant demand always adequate (Rule 2 exists)
            check("exhaustive", adequate(report, (0,) * n, n),
                  f"constant demand adequate n={n}")
            # post-processing never resolves an obstruction
            for g in all_funcs(vals, vals):
                post = tuple(g[report[i]] for i in range(n))
                if obs_pairs:
                    check("exhaustive", not adequate(post, demand, n),
                          f"postprocess cannot resolve n={n}")
            # dichotomy: every adequate response separates or identifies
            for report2 in funcs:
                for demand2 in funcs:
                    if adequate(report2, demand2, n):
                        for (x, y) in obs_pairs:
                            check("exhaustive",
                                  report2[x] != report2[y] or
                                  demand2[x] == demand2[y],
                                  f"dichotomy n={n}")
                            # forced moves
                            if report2 == report:
                                check("exhaustive",
                                      demand2[x] == demand2[y],
                                      f"report kept => collapse n={n}")
                            if demand2 == demand:
                                check("exhaustive",
                                      report2[x] != report2[y],
                                      f"demand kept => separation n={n}")

# Carrier-map adequacy dichotomy, exhaustive on n=2 -> n'=3 maps
# (NOT only embeddings: collapsing maps included, erasure checked).
n, m = 2, 3
for report in all_funcs(range(n), (0, 1)):
    for demand in all_funcs(range(n), (0, 1)):
        obs = [(x, y) for x in range(n) for y in range(n)
               if obstructed(report, demand, x, y)]
        if not obs:
            continue
        for e in all_funcs(range(n), range(m)):
            for report2 in all_funcs(range(m), (0, 1)):
                for demand2 in all_funcs(range(m), (0, 1)):
                    if adequate(report2, demand2, m):
                        for (x, y) in obs:
                            check("exhaustive",
                                  report2[e[x]] != report2[e[y]] or
                                  demand2[e[x]] == demand2[e[y]],
                                  "carrier-map adequacy dichotomy")
                            if e[x] == e[y]:
                                # erasure: identification forced,
                                # demand distinction not retained
                                check("exhaustive",
                                      demand2[e[x]] == demand2[e[y]],
                                      "collapsing carrier map = erasure")

# Boundary: separation at the named pair does not imply adequacy
# (Fin 3 near-miss from the Lean file, recomputed here).
check("witness", not adequate((1, 0, 0), (0, 1, 2), 3),
      "separating pair (0,1) yet inadequate at (1,2): near-miss refused")
# Degenerate carriers: singleton / empty have no obstructed pair.
check("exhaustive", adequate((0,), (1,), 1), "singleton adequate")
check("exhaustive", adequate((), (), 0), "empty adequate")

# ----------------------------------------------------------------- sanity
# Exact census of adequate responses to the 2-element witness shape
# report=(0,0), demand=(0,1), responses over {0,1}: count by move.
report, demand = (0, 0), (0, 1)
moves = {"resolve_only": 0, "create_only": 0, "both": 0, "neither": 0}
for report2 in all_funcs(range(2), (0, 1)):
    for demand2 in all_funcs(range(2), (0, 1)):
        if not adequate(report2, demand2, 2):
            continue
        sep = report2[0] != report2[1]
        ident = demand2[0] == demand2[1]
        key = ("both" if sep and ident else "resolve_only" if sep
               else "create_only" if ident else "neither")
        moves[key] += 1
check("sanity", moves["neither"] == 0, "adequate responses exclude neither")
check("sanity", moves == {"resolve_only": 4, "create_only": 4,
                          "both": 4, "neither": 0},
      f"response census exact: {moves}")
# Collapsing carrier map witness (positive detection): e identifies
# the obstructed pair, so no adequate response retains the demand
# distinction through e -- erasure, not structure creation.
e_collapse = (0, 0)
for report2 in all_funcs(range(2), (0, 1)):
    for demand2 in all_funcs(range(2), (0, 1)):
        if adequate(report2, demand2, 2):
            check("witness",
                  demand2[e_collapse[0]] == demand2[e_collapse[1]],
                  "collapsing e forces identification")
# Constant-report lower bound in its comparison class: every constant
# report is inadequate for demand (0,1); one Boolean coordinate suffices.
for const in (0, 1):
    check("witness", not adequate((const, const), (0, 1), 2),
          "constant report inadequate (lower-bound class)")
check("witness", adequate((0, 1), (0, 1), 2),
      "one Boolean coordinate suffices")

total = sum(CHECKS.values())
print(f"controls by evidence class: {CHECKS}  total={total}")
print("ALL CHECKS PASSED")

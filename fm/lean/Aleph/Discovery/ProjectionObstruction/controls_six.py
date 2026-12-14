#!/usr/bin/env python3
"""Exact controls for Aleph.Discovery.SixPredicates (piece 3, paper 110).

Evidence classes:
  E = finite exhaustive verification over the stated finite scope
  W = executable construction witness (named model / positive detection)
  S = arithmetic sanity on a supplied value (labelled, not recomputed)

Scope: X = Bool x Bool, M = Bool, p(a,b)=a, i(a)=(a,false), all 256
maps T : X -> X, all 15 equivalence relations (partitions) on X as
zero relations, all 4 sections of p. Exact int/bool only, no floats.
This enumerates the manuscript's carrier; it does not prove the
general implication graph (the Lean theorems do), it checks that the
finite graph, truth patterns, and named models match the formalization.
"""
from itertools import product

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

X = [(a, b) for a in (0, 1) for b in (0, 1)]
NAMES = ["E", "D", "PM", "CD", "LI", "OZ"]
COUNTS = {"E": 0, "W": 0, "S": 0}


def check(cls, cond, label):
    COUNTS[cls] += 1
    assert cond, f"FAIL {cls} {label}"


def p(x):
    return x[0]


def i0(m):
    return (m, 0)


def predicates(T, Z, sec=i0):
    S = lambda m: p(T(sec(m)))
    return {
        "E": any(T(sec(m)) != sec(p(T(sec(m)))) for m in (0, 1)),
        "D": not all(p(T(x)) == p(T(y)) for x in X for y in X if p(x) == p(y)),
        "PM": any(S(m) != m for m in (0, 1)),
        "CD": any(p(T(T(sec(m)))) != S(S(m)) for m in (0, 1)),
        "LI": all(T(sec(m)) == sec(p(T(sec(m)))) for m in (0, 1)),
        "OZ": all(Z(T(sec(m)), sec(p(T(sec(m))))) for m in (0, 1)),
    }


def partitions():
    out = []

    def rec(idx, assign, nb):
        if idx == 4:
            out.append(tuple(assign))
            return
        for b in range(nb + 1):
            assign.append(b)
            rec(idx + 1, assign, max(nb, b + 1))
            assign.pop()

    rec(0, [], 0)
    return out


PARTS = partitions()
check("W", len(PARTS) == 15, "15 partitions of a 4-element carrier")

HOLDS = {("CD", "E"), ("CD", "D"), ("LI", "OZ")}
patterns = set()
counter = {}
for Tvals in product(X, repeat=4):
    T = lambda x, Tvals=Tvals: Tvals[X.index(x)]
    for part in PARTS:
        Z = lambda x, y, part=part: part[X.index(x)] == part[X.index(y)]
        pr = predicates(T, Z)
        patterns.add(tuple(pr[n] for n in NAMES))
        # E: the three implications, LI = not E, descent/LI kill CD
        check("E", not pr["CD"] or pr["E"], "CD -> E")
        check("E", not pr["CD"] or pr["D"], "CD -> D")
        check("E", not pr["LI"] or pr["OZ"], "LI -> OZ")
        check("E", pr["LI"] == (not pr["E"]), "LI iff not E")
        check("E", pr["D"] or not pr["CD"], "descent -> not CD")
        check("E", not pr["LI"] or not pr["CD"], "LI -> not CD")
        check("E", pr["OZ"] or pr["E"], "not OZ -> E (reflexive Z)")
        for a in NAMES:
            for b in NAMES:
                if a != b and pr[a] and not pr[b]:
                    counter.setdefault((a, b), (Tvals, part))

check("W", len(patterns) == 16, f"16 truth patterns, got {len(patterns)}")
for a in NAMES:
    for b in NAMES:
        if a == b:
            continue
        if (a, b) in HOLDS:
            check("E", (a, b) not in counter, f"{a}->{b} has no countermodel")
        else:
            check("W", (a, b) in counter, f"{a}->{b} refuted by a finite model")

# Theorem 2 over every section of p and every T: selected map descends
# iff fiber law. Sections are i(m) = (m, f(m)), f : Bool -> Bool.
for fvals in product((0, 1), repeat=2):
    sec = lambda m, fvals=fvals: (m, fvals[m])
    check("E", all(p(sec(m)) == m for m in (0, 1)), "section law")
    for Tvals in product(X, repeat=4):
        T = lambda x, Tvals=Tvals: Tvals[X.index(x)]
        S = lambda m: p(T(sec(m)))
        descends = all(S(p(x)) == p(T(x)) for x in X)
        fiber_law = all(
            p(T(x)) == p(T(y)) for x in X for y in X if p(x) == p(y)
        )
        check("E", descends == fiber_law, "Thm2 selected descends iff fiber law")

# Proposition 3 finite form: sections of the class map of a partition;
# more than one section iff some class identifies two distinct marks.
for part in PARTS:
    classes = sorted(set(part))
    q = lambda x, part=part: part[X.index(x)]
    sections = [
        s for s in product(X, repeat=len(classes))
        if all(q(s[classes.index(c)]) == c for c in classes)
    ]
    identifies = any(
        x != y and q(x) == q(y) for x in X for y in X
    )
    check("E", (len(sections) > 1) == identifies,
          "Prop3 distinct sections iff identified marks")
    check("E", all(any(q(x) == c for x in X) for c in classes),
          "Prop3 class map surjective")
    check("E", all((q(x) == q(y)) == (part[X.index(x)] == part[X.index(y)])
                   for x in X for y in X), "Prop3 kernel is ZeroRel")

# Named manuscript models (positive detection first: defect model
# must fire CD; identity must be clean on every detector).
MODELS = {
    "identity": (lambda x: x,
                 dict(E=False, D=False, PM=False, CD=False, LI=True)),
    "flip_reported": (lambda x: (1 - x[0], x[1]),
                      dict(E=False, D=False, PM=True, CD=False, LI=True)),
    "toggle_hidden": (lambda x: (x[0], 1 - x[1]),
                      dict(E=True, D=False, PM=False, CD=False, LI=False)),
    "descent_failure": (lambda x: (1 - x[0], 1) if x[1] else (x[0], 0),
                        dict(E=False, D=True, PM=False, CD=False, LI=True)),
    "flip_both": (lambda x: (1 - x[0], 1 - x[1]),
                  dict(E=True, D=False, PM=True, CD=False, LI=False)),
    "composition_defect": (lambda x: (x[1], 1 - x[0]),
                           dict(E=True, D=True, PM=True, CD=True, LI=False)),
}
for name, (T, want) in MODELS.items():
    got = predicates(T, lambda x, y: x == y)
    for k, v in want.items():
        check("W", got[k] == v, f"model {name} {k}={v}")
    check("W", got["OZ"] == want["LI"], f"model {name} OZ(eq) iff LI")
    got_total = predicates(T, lambda x, y: True)
    check("W", got_total["OZ"], f"model {name} OZ(total) always")

# Manuscript's recorded selected maps for the defect model:
# S1 = const false, S2 = not, S2 != S1 o S1. Supplied values checked
# against the construction (recomputed here, not merely asserted).
T = lambda x: (x[1], 1 - x[0])
S1 = [p(T(i0(m))) for m in (0, 1)]
S2 = [p(T(T(i0(m)))) for m in (0, 1)]
check("W", S1 == [0, 0] and S2 == [1, 0], "S1 const false, S2 = not")
check("W", S2 != [S1[S1[m]] for m in (0, 1)], "S2 != S1 o S1")

print("controls by class:", COUNTS)
print("TOTAL", sum(COUNTS.values()), "controls, all passed")

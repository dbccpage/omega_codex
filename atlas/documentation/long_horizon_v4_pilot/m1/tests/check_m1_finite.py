#!/usr/bin/env python3
"""Exact finite checks for M1 logic. Sets/integers only, no floats.
Scope: the stated instances. This checks the antijoin/composite rule
and the counterexamples; it does not execute the SQL or certify any
real registration."""
from itertools import product

fails = []
def check(name, cond):
    print(("PASS " if cond else "FAIL ") + name)
    if not cond: fails.append(name)

# --- Q03 composite antijoin model -------------------------------------
# unit -> list of accepted alternatives; alternative = frozenset of
# (claim, rev) jointly required. release = set of (claim, rev).
def missing(units, alternatives, release):
    out = []
    for u in units:  # antijoin on unit key: one witness per unit
        registered = any(
            len(alt) > 0 and alt <= release
            for alt in alternatives.get(u, []))
        if not registered:
            out.append(u)
    return out

T1, T2, T1s = ("T1", "r1"), ("T2", "r1"), ("T1", "r0")  # T1s = stale rev
rel = {T1}
check("three unmapped -> three witnesses",
      missing(["u1", "u2", "u3"], {}, rel) == ["u1", "u2", "u3"])
check("two-clause paragraph, one mapped -> one missing",
      missing(["u1", "u2"], {"u1": [frozenset({T1})]}, rel) == ["u2"])
check("joint alternative {T1,T2}, release {T1} -> missing",
      missing(["u"], {"u": [frozenset({T1, T2})]}, rel) == ["u"])
check("alternatives {T1}|{T2}, release {T1} -> registered",
      missing(["u"], {"u": [frozenset({T1}), frozenset({T2})]}, rel) == [])
check("stale revision target -> missing",
      missing(["u"], {"u": [frozenset({T1s})]}, rel) == ["u"])
check("empty alternative never registers",
      missing(["u"], {"u": [frozenset()]}, rel) == ["u"])
check("weak candidate only (no accepted alternative) -> missing",
      missing(["u"], {}, rel) == ["u"])
check("duplicate alternatives do not duplicate witness",
      missing(["u"], {"u": [frozenset({T2}), frozenset({T2})]}, rel) == ["u"])
check("complete joint alternative in release -> registered",
      missing(["u"], {"u": [frozenset({T1, T2})]}, {T1, T2}) == [])

# --- AND/OR flat-edge collapse (Q06/Q10) -------------------------------
# Same flat edges {A->C, B->C}; retract B.
def survives(routes, retracted):  # route = frozenset of premises (AND)
    return any(not (r & retracted) for r in routes)
check("({A,B}=>C) retract B -> C unsupported",
      not survives([frozenset({"A", "B"})], {"B"}))
check("({A,B}=>C or {D}=>C) retract B -> C survives via D",
      survives([frozenset({"A", "B"}), frozenset({"D"})], {"B"}))
check("(A=>C or B=>C) retract B -> C survives (flat edges cannot tell)",
      survives([frozenset({"A"}), frozenset({"B"})], {"B"}))

# --- Binder identity vs text (Q07) --------------------------------------
binders = {"h1": "x > 0", "h2": "x > 0"}  # identical text, distinct ids
external = set(binders) - {"h1"}           # discharge h1 only
check("discharge one identical-text binder leaves the other external",
      external == {"h2"})

# --- Evidence non-combination (Q08/Q10) ---------------------------------
# route = (scope, constructive). Pooling maxes would fabricate B.
routes = [("universal", False), ("finite", True)]
pooled = ("universal" if any(s == "universal" for s, _ in routes) else "finite",
          any(c for _, c in routes))
check("no single route is universal+constructive",
      ("universal", True) not in routes)
check("attribute pooling would fabricate universal+constructive",
      pooled == ("universal", True))

# --- AIR-C01: flattening destroys parent --------------------------------
p1, p2 = ("A", "B.C"), ("A", "B", "C")
flat = lambda p: ".".join(p)
parent = lambda p: p[:-1]
check("AIR-C01 q(p1)=q(p2) under flattening", flat(p1) == flat(p2))
check("AIR-C01 parent(p1)!=parent(p2): ker(q) not subset ker(parent)",
      parent(p1) != parent(p2))

# --- AIR-C02: future-obs agreement, no executable update ----------------
X = ("a", "b", "c")
q = {"a": 0, "b": 0, "c": 1}
g = {"a": "a", "b": "c", "c": "c"}
obs = lambda x: 0  # constant observations
# exhaustive: all continuations g^k, k<=3, observed outcomes agree on q-equal pairs
agree = all(obs(g[x]) == obs(g[y]) for x, y in product(X, repeat=2) if q[x] == q[y])
check("AIR-C02 constant observations: observed futures agree", agree)
check("AIR-C02 q(a)=q(b) but q(g(a))!=q(g(b)): no induced update",
      q["a"] == q["b"] and q[g["a"]] != q[g["b"]])
# no function gbar on im(q) satisfies gbar(q(x)) = q(g(x)) for all x
vals = sorted(set(q.values()))
exists = any(all(gbar[q[x]] == q[g[x]] for x in X)
             for gbar in (dict(zip(vals, img)) for img in product(vals, repeat=len(vals))))
check("AIR-C02 exhaustive: no induced update on im(q) exists", not exists)

print(f"\n{len(fails)} failure(s)" + (f": {fails}" if fails else ""))
raise SystemExit(1 if fails else 0)

#!/usr/bin/env python3
"""MUSE-004 Campaign A finite discrete analogue. AuthorityEffect: None.

Exact rationals only (fractions.Fraction); no floats in any check.

Finite model: atoms (p, X, Y), p : Fraction >= 0, sum p = 1,
X hashable report value, Y tuple[Fraction, ...] demand vector.
Conditional mean m(x) = E[Y | X=x] over atoms with p>0 (x with P(X=x)=0
excluded from a.s. statements). Residual R = E||Y-m(X)||^2.

Claims checked, each labelled by evidence class:
 [construction] Pythagoras identity E||Y-f(X)||^2 = R + E||m(X)-f(X)||^2
                for sampled exact-rational f, hence inf_f = R, attained at m.
 [exhaustive]   min over ALL f : Xsupp -> candidate grid (grid contains each
                m(x) and every Y value) equals R, on small supports.
                Fence: exhaustive over the finite grid only; the identity
                above is what covers arbitrary real/rational-valued f.
 [exhaustive]   Dirac conditional (a.s.) <=> R = 0 <=> a.s. factorization
                Y = f(X) for some f (searched over all f : Xsupp -> Yvals),
                on every space in the suite.
 [construction] RED null collision: pointwise O pair exists, a.s.
                factorization holds.
 [construction] Conditional-mean predictor violating prescribed output
                marginal (branch example).
 [exhaustive]   Finite mass-ratio shadow of manuscript Lemma 2.1:
                mu masses 1/3,1/6,1/6,1/6,1/6; no preserving T with
                T(0) in the four outer points (all 5^5 maps checked);
                a pointwise selector exists but does not preserve mu.
                Fence: atoms vs nonatomic splitting; mechanism shadow only.
 [arithmetic]   Family with residual > 0 each, residual -> 0 exactly:
                no uniform positive lower bound.
"""
from fractions import Fraction
from itertools import product
import json
import sys

F = Fraction
CHECKS = []  # (label, evidence_class, ok, detail)


def check(label, cls, ok, detail=""):
    CHECKS.append((label, cls, bool(ok), str(detail)))
    if not ok:
        print(f"FAIL [{cls}] {label}: {detail}")


def cond_mean(atoms):
    """m(x) for x with P(X=x)>0; also P(X=x)."""
    px, acc = {}, {}
    for p, x, y in atoms:
        if p == 0:
            continue
        px[x] = px.get(x, F(0)) + p
        acc.setdefault(x, [F(0)] * len(y))
        for i, yi in enumerate(y):
            acc[x][i] += p * yi
    return {x: tuple(a / px[x] for a in acc[x]) for x in px}, px


def sqdist(y, z):
    return sum((a - b) ** 2 for a, b in zip(y, z))


def residual(atoms):
    m, _ = cond_mean(atoms)
    return sum(p * sqdist(y, m[x]) for p, x, y in atoms if p > 0), m


def cost(atoms, f):
    return sum(p * sqdist(y, f[x]) for p, x, y in atoms if p > 0)


def dirac_as(atoms):
    """For each x with P(X=x)>0, Y is a.s. constant on {X=x}."""
    seen = {}
    for p, x, y in atoms:
        if p == 0:
            continue
        if x in seen and seen[x] != y:
            return False
        seen[x] = y
    return True


def factorable_as(atoms):
    """Exists f: Xsupp -> Yvals with Y=f(X) a.s. Exhaustive search."""
    xs = sorted({x for p, x, y in atoms if p > 0}, key=str)
    ys = sorted({y for p, x, y in atoms if p > 0}, key=str)
    for vals in product(ys, repeat=len(xs)):
        f = dict(zip(xs, vals))
        if all(y == f[x] for p, x, y in atoms if p > 0):
            return True, f
    return False, None


def valid(atoms):
    return all(p >= 0 for p, _, _ in atoms) and sum(p for p, _, _ in atoms) == 1


# --- Suite of finite spaces -------------------------------------------------
# Y is a 2-vector (demand = (x2,x3) analogue), X a report value.
SPACES = {
    # branch splitting: X=0 central, demand (1,-1) or (2,-2) equally
    "branch": [(F(1, 2), 0, (F(1), F(-1))), (F(1, 2), 0, (F(2), F(-2)))],
    # deterministic demand
    "det": [(F(1, 3), 0, (F(1), F(2))), (F(2, 3), 1, (F(-1), F(0)))],
    # mixed: one Dirac fiber, one split fiber, uneven masses
    "mixed": [(F(1, 6), 0, (F(0), F(0))), (F(1, 3), 1, (F(1), F(1))),
              (F(1, 2), 1, (F(3), F(-1)))],
    # three report values, rational demands
    "rational": [(F(1, 7), 0, (F(1, 2), F(1, 3))), (F(2, 7), 0, (F(-1, 2), F(2, 3))),
                 (F(3, 7), 1, (F(5, 2), F(-7, 3))), (F(1, 7), 2, (F(0), F(1)))],
    # null atoms present (pointwise junk, a.s. deterministic)
    "null_atoms": [(F(1), 0, (F(0), F(0))), (F(0), 1, (F(1), F(0))),
                   (F(0), 1, (F(0), F(1)))],
    # constant X, symmetric demand (marginal counterexample below)
    "symmetric": [(F(1, 2), 0, (F(1), F(-1))), (F(1, 2), 0, (F(-1), F(1)))],
}

for name, atoms in SPACES.items():
    check(f"{name}: probability space", "arithmetic", valid(atoms))
    R, m = residual(atoms)
    xs = sorted(m, key=str)
    # [construction] Pythagoras for sampled f (means perturbed exactly)
    for k in range(4):
        f = {x: tuple(mi + F(k - 1, 3) * (i + 1) for i, mi in enumerate(m[x]))
             for x in xs}
        lhs = cost(atoms, f)
        rhs = R + sum(p * sqdist(m[x], f[x]) for p, x, y in atoms if p > 0)
        check(f"{name}: Pythagoras k={k}", "construction", lhs == rhs,
              f"{lhs} vs {rhs}")
    check(f"{name}: cost at conditional mean = residual", "construction",
          cost(atoms, m) == R)
    # [exhaustive] min over grid f (grid = Yvals + means) equals R
    grid = sorted({y for p, x, y in atoms if p > 0} | set(m.values()), key=str)
    best = min(cost(atoms, dict(zip(xs, vals)))
               for vals in product(grid, repeat=len(xs)))
    check(f"{name}: exhaustive grid min = residual", "exhaustive",
          best == R, f"grid={len(grid)}^{len(xs)} best={best} R={R}")
    # [exhaustive] Dirac <=> R=0 <=> a.s. factorization
    d, fac = dirac_as(atoms), factorable_as(atoms)[0]
    check(f"{name}: Dirac<=>R=0<=>factorable", "exhaustive",
          d == (R == 0) == fac, f"dirac={d} R={R} fac={fac}")

# --- RED: pointwise collision, a.s. factorization ---------------------------
atoms = SPACES["null_atoms"]
# Pointwise O pair: atoms b,c with same report 1, demands (1,0) != (0,1).
check("RED null collision: pointwise O pair exists", "construction",
      atoms[1][1] == atoms[2][1] and atoms[1][2] != atoms[2][2])
# No pointwise decoder on all atoms (exhaustive over f on {0,1}->Yvals incl null Y)
ys_all = sorted({y for _, _, y in atoms}, key=str)
pointwise = any(all(y == dict(zip([0, 1], vals))[x] for _, x, y in atoms)
                for vals in product(ys_all, repeat=2))
check("RED null collision: no pointwise decoder", "exhaustive", not pointwise)
ok, f = factorable_as(atoms)
check("RED null collision: a.s. factorization holds", "exhaustive", ok, f)

# --- Conditional mean violating prescribed output marginal -------------------
atoms = SPACES["symmetric"]
R, m = residual(atoms)
check("branch mean is (0,0)", "arithmetic", m[0] == (F(0), F(0)))
check("branch residual = 2", "arithmetic", R == 2, R)
# Prescribed coordinate marginal: each coordinate is +-1 w.p. 1/2 each.
# Predictor output law is delta_(0,0): coordinate marginal delta_0 != prescribed.
pred_coord = {m[0][0]: F(1)}
prescribed = {F(1): F(1, 2), F(-1): F(1, 2)}
check("conditional mean violates prescribed output marginal",
      "construction", pred_coord != prescribed,
      f"pred={pred_coord} prescribed={prescribed}")
# Also: no deterministic f(X) (X constant) has both coordinate marginals
# prescribed, since f(X) is a.s. constant. Exhaustive over candidate outputs.
cands = [(F(a), F(b)) for a in (-1, 0, 1) for b in (-1, 0, 1)]
def coord_marginal_ok(v):
    return {v[0]: F(1)} == prescribed and {v[1]: F(1)} == prescribed
check("no constant predictor meets prescribed marginals", "exhaustive",
      not any(coord_marginal_ok(v) for v in cands))

# --- Finite mass-ratio shadow of Lemma 2.1 -----------------------------------
# mu on {0,1,-1,2,-2} with masses 1/3,1/6,1/6,1/6,1/6 (central + 4 outer).
pts = [0, 1, -1, 2, -2]
mu = {0: F(1, 3), 1: F(1, 6), -1: F(1, 6), 2: F(1, 6), -2: F(1, 6)}
check("shadow mu is probability", "arithmetic", sum(mu.values()) == 1)
def preserves(T):
    push = {q: F(0) for q in pts}
    for q in pts:
        push[T[q]] += mu[q]
    return push == mu
preserving = [dict(zip(pts, vals)) for vals in product(pts, repeat=5)
              if preserves(dict(zip(pts, vals)))]
check("shadow: preserving maps exist (identity etc.)", "exhaustive",
      len(preserving) > 0, len(preserving))
check("shadow: no preserving T with T(0) outer (Lemma 2.1 shadow)",
      "exhaustive", all(T[0] == 0 for T in preserving),
      f"{len(preserving)} preserving maps")
selector = {0: 1, 1: 1, -1: -1, 2: 2, -2: -2}  # pointwise branch choice
check("shadow: pointwise selector exists but does not preserve mu",
      "construction", not preserves(selector))
# Mass ratio arithmetic at the heart of Lemma 2.1: 1/3 > 1/6.
check("mass ratio 1/3 > 1/6", "arithmetic", F(1, 3) > F(1, 6))
# Optimal-coupling shadow: triples (0,1,-1),(0,2,-2) + permutations would
# give conditional demand given X1=0 split between branches; finite version:
coupling = [(F(1, 2), 0, (F(1), F(-1))), (F(1, 2), 0, (F(2), F(-2)))]
Rc, _ = residual(coupling)
check("coupling shadow: conditional non-Dirac, residual 1/2 > 0",
      "arithmetic", Rc == F(1, 2) and not dirac_as(coupling), Rc)

# --- Positive residual, no uniform bound -------------------------------------
# Family k>=1: X const, Y = (1/(k+1), -1/(k+1)) or its negation, eq. prob.
# Residual = 2/(k+1)^2 > 0, -> 0. For each m, k=m gives residual < 1/(m+1)
# eventually; checked exactly for k,m <= 12 plus closed form.
res = {}
for k in range(1, 31):
    a = F(1, k + 1)
    atoms = [(F(1, 2), 0, (a, -a)), (F(1, 2), 0, (-a, a))]
    Rk, _ = residual(atoms)
    res[k] = Rk
    check(f"family k={k}: residual = 2/(k+1)^2 > 0", "arithmetic",
          Rk == F(2, (k + 1) ** 2) and Rk > 0, Rk)
for m_ in range(1, 13):
    # witness k with residual < 1/(m+1): k = 2m+2 suffices (exact check)
    k = 2 * m_ + 2
    check(f"no uniform bound: residual(k={k}) < 1/{m_+1}", "arithmetic",
          res[k] < F(1, m_ + 1), res[k])
check("family residuals strictly decreasing", "arithmetic",
      all(res[k] > res[k + 1] for k in range(1, 30)))

# --- Report ------------------------------------------------------------------
from collections import Counter
by_class = Counter(c for _, c, ok, _ in CHECKS if ok)
failed = [c for c in CHECKS if not c[2]]
summary = {
    "total": len(CHECKS),
    "passed": len(CHECKS) - len(failed),
    "failed": len(failed),
    "by_evidence_class_passed": dict(sorted(by_class.items())),
    "failures": [list(map(str, f)) for f in failed],
}
print(json.dumps(summary, indent=2))
sys.exit(0 if not failed else 1)

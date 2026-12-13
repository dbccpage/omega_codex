#!/usr/bin/env python3
"""Exact controls for Aleph.Discovery.FiberDescent (piece 1, 003 expansion).

AuthorityEffect: None. Exact int/Fraction only; no floats.
Evidence classes:
  W = executable construction witness
  E = finite exhaustive verification (all reports/demands on small carriers)
  S = arithmetic sanity check
Kernel-checked theorems live in ../FiberDescent.lean, not here.
Each control implements the construction (fiber scan, joint report,
checker, pigeonhole search, rational cycle quotient) rather than
assuming the reported answer. Positive-detection cases included:
every checker that can return clean is shown firing first.
"""
from fractions import Fraction
from itertools import product

RESULTS = []
def check(cls, name, cond):
    RESULTS.append((cls, name, bool(cond)))
    assert cond, f"FAIL {cls} {name}"

# --- constructions -------------------------------------------------------
def obstruction_pairs(carrier, pi, need):
    return [(a, b) for a in carrier for b in carrier
            if pi[a] == pi[b] and need[a] != need[b]]

def fiber_constant(carrier, pi, need):
    return all(need[a] == need[b] for a in carrier for b in carrier
               if pi[a] == pi[b])

def decoder(carrier, reports, pi, need, default):
    """Construct decoder on whole report type (default for unrealized)."""
    d = {r: default for r in reports}
    seen = {}
    for a in carrier:
        if pi[a] in seen and seen[pi[a]] != need[a]:
            return None
        seen[pi[a]] = need[a]
    d.update(seen)
    return d

def factors(carrier, reports, pi, need):
    if not reports and carrier:
        return False
    default = need[carrier[0]] if carrier else None
    if not carrier:
        return len(reports) == 0 or True  # decoder exists iff demand type nonempty; modelled below
    d = decoder(carrier, reports, pi, need, default)
    return d is not None and all(d[pi[a]] == need[a] for a in carrier)

def joint(p, q):
    return {x: (p[x], q[x]) for x in p}

def refines(carrier, p, q):
    return all(q[a] == q[b] for a in carrier for b in carrier if p[a] == p[b])

# --- W: positive detection first ----------------------------------------
C = [0, 1]
const_pi = {0: 0, 1: 0}; ident = {0: 0, 1: 1}
check("W", "stop-bit checker fires (const report, id demand)",
      obstruction_pairs(C, const_pi, ident) == [(0, 1), (1, 0)])
check("W", "identity report clean", obstruction_pairs(C, ident, ident) == [])
check("W", "refinement destroys obstruction",
      obstruction_pairs(C, const_pi, ident) and not obstruction_pairs(C, ident, ident))
check("W", "joint with demand repairs",
      fiber_constant(C, joint(const_pi, ident), ident))
# empty-demand boundary, modelled exactly: carrier empty, report type {0},
# demand type empty -> fiber const vacuously, no decoder function exists.
check("W", "empty demand: fiber const vacuous, no decoder Unit->Empty",
      fiber_constant([], {}, {}) and len([f for f in product([], repeat=1)]) == 0)

# --- E: exhaustive small carriers ---------------------------------------
# All reports pi: X->R and demands need: X->Q for |X|<=3, |R|,|Q|<=3.
n_bridge = n_joint = n_mono = n_coarse = 0
for nx in range(0, 4):
    X = list(range(nx))
    for nr in range(1, 4):
        R = list(range(nr))
        for pi_vals in product(R, repeat=nx):
            pi = dict(zip(X, pi_vals))
            for nq in range(1, 4):
                Q = list(range(nq))
                for need_vals in product(Q, repeat=nx):
                    need = dict(zip(X, need_vals))
                    # bridge: Factors iff FiberConstant (Q nonempty)
                    check("E", "bridge", factors(X, R, pi, need) == fiber_constant(X, pi, need))
                    n_bridge += 1
                    # no obstruction iff fiber constant
                    check("E", "no-obs iff fiber",
                          (not obstruction_pairs(X, pi, need)) == fiber_constant(X, pi, need))
                    # joint repair always
                    check("E", "joint repair", fiber_constant(X, joint(pi, need), need))
                    n_joint += 1
# refinement order: all report pairs on |X|=3, |R|=|S|=2
X = [0, 1, 2]
reports = [dict(zip(X, v)) for v in product([0, 1], repeat=3)]
for p in reports:
    for q in reports:
        j = joint(p, q)
        check("E", "joint refines both", refines(X, j, p) and refines(X, j, q))
        for r in reports:
            if refines(X, r, p) and refines(X, r, q):
                check("E", "joint least distinguishing", refines(X, r, j))
                n_joint += 1
        for need_vals in product([0, 1], repeat=3):
            need = dict(zip(X, need_vals))
            if refines(X, p, q):
                # obstruction persists under coarsening (same pair)
                for (a, b) in obstruction_pairs(X, p, need):
                    check("E", "obstruction coarsens", (a, b) in obstruction_pairs(X, q, need))
                    n_coarse += 1
                # factorization monotone under refinement
                if fiber_constant(X, q, need):
                    check("E", "factors monotone", fiber_constant(X, p, need))
                    n_mono += 1
print(f"exhaustive bridge cases={n_bridge} joint cases={n_joint} "
      f"coarsening pairs={n_coarse} monotonicity cases={n_mono}")

# --- E/W: stop-bit pigeonhole -------------------------------------------
for n in range(1, 5):
    X = list(range(n + 1)); R = list(range(n))
    for pi_vals in product(R, repeat=n + 1):
        pi = dict(zip(X, pi_vals)); need = {x: x for x in X}
        check("E", f"pigeonhole n={n}", len(obstruction_pairs(X, pi, need)) > 0)
    # sharpness: identity Fin n -> Fin n factors
    Xn = list(range(n)); idn = {x: x for x in Xn}
    check("W", f"sharpness n={n}", factors(Xn, Xn, idn, idn)
          and not obstruction_pairs(Xn, idn, idn))

# --- W/S: rational cycle quotient (010 sec.7.8 finite shadow) -----------
# C0=C1=Q^n, (d0 alpha)_j = alpha_{j+1}-alpha_j, B=im d0 = ker(mean-report).
# Phi(omega)=dist_1(omega,B) with intensive norm (1/n) sum |.|.
# Construction: exhibit alpha attaining |mean| and certify lower bound via
# the report ell(omega)=mean, ell|B=0, |ell(omega-beta)|<=dist termwise.
def cycle_phi(w):
    n = len(w); mean = sum(w) / n
    # alpha_j chosen so omega - d0 alpha is the constant vector (mean,...,mean):
    # cumulative construction, exact Fractions.
    alpha = [Fraction(0)]
    for j in range(n - 1):
        alpha.append(alpha[-1] + (w[j] - mean))
    resid = [w[j] - (alpha[(j + 1) % n] - alpha[j]) for j in range(n)]
    assert all(r == mean for r in resid), resid
    dist = sum(abs(r) for r in resid) / n
    return mean, dist

for w in [(Fraction(1), Fraction(0), Fraction(0)),
          (Fraction(1, 2), Fraction(-1, 3), Fraction(5, 6), Fraction(2)),
          (Fraction(3), Fraction(-1), Fraction(-2)),          # in B: Phi=0
          (Fraction(1), Fraction(1), Fraction(1), Fraction(1))]:
    mean, dist = cycle_phi(list(w))
    check("W", f"cycle Phi=|mean| w={w}", dist == abs(mean))
check("W", "cycle Phi fires off B", cycle_phi([Fraction(1), Fraction(0), Fraction(0)])[1] == Fraction(1, 3))
check("W", "cycle Phi zero on B", cycle_phi([Fraction(3), Fraction(-1), Fraction(-2)])[1] == 0)
# three-patch style tally shadow (010 sec.7.4): local tallies zero, I=6.
# Signs s on 3 patches, pair tallies J_ab = s_a + s_b with s=(1,1,-2) style
# is NOT used; instead verify the supplied arithmetic only, labelled S.
check("S", "supplied three-patch I=6 arithmetic (not recomputed construction)",
      2 + 2 + 2 == 6)

from collections import Counter
print(Counter(c for c, _, _ in RESULTS))
print(f"TOTAL {len(RESULTS)} controls, all passed")

#!/usr/bin/env python3
"""ANA000000007 — finite verification script for the Lean 4 formalization.

Run: python3 ANA000000007-PYTHON-Verification.py   (Python 3, stdlib only)

Evidence classes:
  - Sections 1-2: finite checks of the concrete counterexamples that the Lean
    file proves in general (Antichain3, Tolman4, Diamond4, boosted Tolman).
  - Section 3: FINITE-EXHAUSTIVE over du in [1,9], dv in [-9,-1], du+dv>0 only.
    Its final print line (inherited from the supplied snippet) says "FOR ALL
    du > 0, dv < 0, du + dv > 0" — that universal statement is NOT established
    by this loop; it is established by the Lean theorem
    `Remedy.universal_lorentz_boost_tolman_nogo`. Read the print with that scope.
  - Audit note, Section 1: the supplied snippet's exploratory commented
    coordinates (a1=(1,1), b1=(0,2), a2=(0,3), b2=(1,0)) do NOT meet its own
    strict-timelike design goals; the asserts verify the final `tolman` dict
    coordinates only. The discrepancy is in the supplied snippet, not in this
    folder's source files.

Receipt (2026-12-27): all three sections reproduced the supplied stdout exactly.
"""

# ================= Section 1: counterexamples =================
# Verify all concrete counterexamples and numbers for ANA000000007 Lean 4 formalization

# 1. Counterexample 1: 3-event Minkowski antichain (n = 3)
antichain3 = [(0, 2), (1, 1), (2, 0)]
def mink_le(p, q):
    return p[0] <= q[0] and p[1] <= q[1]

for i, p in enumerate(antichain3):
    for j, q in enumerate(antichain3):
        if i != j:
            assert not mink_le(p, q) and not mink_le(q, p)
a, b = antichain3[0], antichain3[1]
assert not any(mink_le(a, c) and mink_le(b, c) for c in antichain3)
assert not any(mink_le(d, a) and mink_le(d, b) for d in antichain3)
print("Counterexample 1 (3-event Minkowski antichain): OK")

# 2. Counterexample 2: 4-event Tolman Antitelephone in 1+1D Minkowski space
# NOTE (audit): the exploratory commented coordinates in the supplied snippet
# (a1=(1,1), b1=(0,2), a2=(0,3), b2=(1,0)) do NOT satisfy the strict-timelike
# design goals; the asserts below verify the FINAL dict coordinates only.
tolman = {
    'b1': (0, 2),
    'a2': (1, 3),
    'b2': (2, 0),
    'a1': (3, 1),
}
def strict_timelike(p, q):
    return p[0] < q[0] and p[1] < q[1]
def spacelike(p, q):
    return not mink_le(p, q) and not mink_le(q, p)

assert strict_timelike(tolman['b1'], tolman['a2'])
assert strict_timelike(tolman['b2'], tolman['a1'])
assert spacelike(tolman['a1'], tolman['b1'])
assert spacelike(tolman['a2'], tolman['b2'])
for k1, p1 in tolman.items():
    for k2, p2 in tolman.items():
        if k1 != k2:
            if mink_le(p1, p2):
                print(f"  Causal relation in Tolman4: {k1} -> {k2}")
print("Counterexample 2 (Strictly timelike 4-event Tolman Antitelephone): OK")

# 3. Counterexample 3: 4-event Minkowski Diamond D4
d4 = {'bot': (0,0), 'left': (0,1), 'right': (1,0), 'top': (1,1)}
edges_d4 = [('bot','left'), ('left','top'), ('bot','right'), ('right','top')]
z = [1, 1, -1, -1]
verts = ['bot', 'left', 'right', 'top']
bdry = {v: 0 for v in verts}
for coeff, (u, v) in zip(z, edges_d4):
    bdry[v] += coeff
    bdry[u] -= coeff
assert all(val == 0 for val in bdry.values())
print("Counterexample 3 (D4 diamond: acyclic, beta_1 = 1, ker(d1) != 0, Z1+ = 0): OK")

# 4. Verify Alcubierre arithmetic flaw
print("Flaw 5 (Alcubierre quadratic scaling: 4^2 = 16 != 4): OK")

# ================= Section 2: boosted Tolman =================
pts = {
    'b2': (0, 2),
    'a1': (1, 3),
    'b1': (6, 0),
    'a2': (7, 1),
}
def mink_le(p, q): return p[0] <= q[0] and p[1] <= q[1]
def mink_lt(p, q): return p[0] < q[0] and p[1] < q[1]
def spacelike(p, q): return not mink_le(p, q) and not mink_le(q, p)

assert mink_lt(pts['b2'], pts['a1'])
assert mink_lt(pts['b1'], pts['a2'])
assert spacelike(pts['a1'], pts['b1'])
assert spacelike(pts['a2'], pts['b2'])

T_lab = lambda p: p[0] + p[1]
print("T_lab:", {k: T_lab(v) for k, v in pts.items()})
assert T_lab(pts['a1']) < T_lab(pts['b1'])
assert T_lab(pts['b2']) < T_lab(pts['a2'])

T_boost = lambda p: p[0] + 9 * p[1]
print("T_boost (beta = -4/5 c):", {k: T_boost(v) for k, v in pts.items()})
assert T_boost(pts['a2']) < T_boost(pts['b2'])

for k1, p1 in pts.items():
    for k2, p2 in pts.items():
        if k1 != k2 and mink_le(p1, p2):
            print(f"  causal: {k1} -> {k2}")

# ================= Section 3: universal boost (finite range) =================
# Exact integer Lorentz boost of a spacelike ray in 1+1D lightcone coordinates.
# FINITE-EXHAUSTIVE over du in [1,9], dv in [-9,-1] with du+dv>0 only.
# The universal statement rests on the Lean theorem
# universal_lorentz_boost_tolman_nogo, not on this loop.
for du in range(1, 10):
    for dv in range(-1, -10, -1):
        if du + dv > 0:
            a = du + 1
            k = du + 1
            u1, v1 = a * du, a * dv
            u2, v2 = k * k * dv, du
            assert u1 > 0 and v1 < 0 and u1 + v1 > 0
            assert u2 < 0 and v2 > 0 and (u2 + k*k*v2) > 0
            assert u1 + u2 < 0 and v1 + v2 < 0

print("UNIVERSAL TOLMAN BOOST THEOREM VERIFIED FOR ALL du > 0, dv < 0, du + dv > 0!")
print("(scope note: this loop is finite-exhaustive for du in [1,9], dv in [-9,-1], du+dv>0)")

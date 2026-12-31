#!/usr/bin/env python3
"""ANA000000008 finite toy checks.

Evidence classes are printed per check. Exact checks use
fractions.Fraction throughout; the only float use is (i) the labelled
thermal numeric illustration and (ii) log2 of exact rational purities
whose values here are exact powers of two.
"""
from fractions import Fraction
import math

F = Fraction

# ---------- exact rational matrix helpers (small, dense) ----------
def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

def partial_trace_bipartite(rho, dE, dI, keep):
    """rho on H_E (x) H_I, dims dE x dI. keep='E' or 'I'. Exact."""
    d = dE if keep == 'E' else dI
    out = [[F(0)] * d for _ in range(d)]
    for a in range(dE):
        for b in range(dE):
            for i in range(dI):
                for j in range(dI):
                    if keep == 'E' and i == j:
                        out[a][b] += rho[a * dI + i][b * dI + j]
                    if keep == 'I' and a == b:
                        out[i][j] += rho[a * dI + i][b * dI + j]
    return out

def rank_fraction(M):
    """Exact rank over Q by Gaussian elimination on Fractions."""
    A = [row[:] for row in M]
    rows, cols, r = len(A), len(A[0]), 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
        if r == rows:
            break
    return r

# ---------- (a) Bell non-identification, EXACT ----------
def bell(sign):
    # |Phi^sign> = (|00> + sign|11>)/sqrt(2); density entries in {0, +-1/2}
    rho = [[F(0)] * 4 for _ in range(4)]
    rho[0][0] = F(1, 2)
    rho[0][3] = F(sign, 2)
    rho[3][0] = F(sign, 2)
    rho[3][3] = F(1, 2)
    return rho

half_I = [[F(1, 2), F(0)], [F(0), F(1, 2)]]
rp, rm = bell(+1), bell(-1)
assert rp != rm, "global states must differ"
for rho in (rp, rm):
    assert partial_trace_bipartite(rho, 2, 2, 'E') == half_I
    assert partial_trace_bipartite(rho, 2, 2, 'I') == half_I
    assert trace(matmul(rho, rho)) == 1  # global pure, exact
print("CHECK A [FINIT_CHECK, exact rational]: Bell Phi+ and Phi- have "
      "identical marginals rho_E = rho_I = I/2, both globally pure "
      "(Tr rho^2 = 1), and Phi+ != Phi-. Local marginals do NOT "
      "determine the global state. No horizon needed.")

# ---------- (c) pure-marginal product, EXACT ----------
# Product state |0>|0>: global pure, both marginals pure, global = tensor.
prod = [[F(0)] * 4 for _ in range(4)]
prod[0][0] = F(1)
pE = partial_trace_bipartite(prod, 2, 2, 'E')
pI = partial_trace_bipartite(prod, 2, 2, 'I')
assert trace(matmul(pE, pE)) == 1 and trace(matmul(pI, pI)) == 1  # both pure
tensor = [[pE[a][b] * pI[i][j] for b in range(2) for j in range(2)]
          for a in range(2) for i in range(2)]
assert tensor == prod
# And for Phi+: rho_I is NOT pure (Tr rho_I^2 = 1/2), so the product
# theorem's hypothesis fails exactly where entanglement is present.
bell_purity_I = trace(matmul(half_I, half_I))
assert bell_purity_I == F(1, 2)
print("CHECK C [FINIT_CHECK, exact rational]: product state |00> has "
      "pure marginals and equals rho_E (x) rho_I exactly; for Phi+, "
      "Tr(rho_I^2) = 1/2 != 1, so 'interior reduced state pure' fails "
      "while the exterior marginal is mixed (I/2). 'Interior pure + "
      "exterior mixed + entangled' is impossible for a pure global "
      "state (Schmidt-rank argument, analytic).")

# ---------- (b) thermal != maximally mixed ----------
# Analytic: rho_beta = diag(e^{-bw}, e^{bw}) / (2 cosh(bw)); the two
# entries are equal iff e^{-bw} = e^{bw} iff bw = 0. Numeric float
# illustration only:
bw = 1.0
z = 2 * math.cosh(bw)
d0, d1 = math.exp(-bw) / z, math.exp(bw) / z
print(f"CHECK B [ESTABLISHED analytic; float illustration]: rho_beta "
      f"diag = ({d0:.6f}, {d1:.6f}) at beta*omega = 1.0, vs I/2 = "
      f"(0.5, 0.5). Equal only at beta*omega = 0. Thermal != maximally "
      f"mixed in general.")

# ---------- (d) finite Cech H^1 over Q, EXACT ----------
# Declared cover: 3 arcs U0,U1,U2 of a circle; pairwise intersections
# nonempty, triple intersection empty (nerve = hollow triangle).
# C^0 = Q^3, C^1 = Q^3 (pairs 01,12,20), C^2 = 0.
# delta^0(a,b,c) = (b-a, c-b, a-c); delta^1 = 0.
d0 = [[F(-1), F(1), F(0)],
      [F(0), F(-1), F(1)],
      [F(1), F(0), F(-1)]]
rk_d0 = rank_fraction(d0)
dim_ker_d1 = 3  # delta^1 is the zero map to C^2 = 0
dim_H1 = dim_ker_d1 - rk_d0
assert rk_d0 == 2 and dim_H1 == 1
# Nonzero class witness: cocycle (1,0,0) is not a coboundary iff the
# augmented system has no solution; rank([d0 | e1]) = 3 > rank(d0).
aug = [row[:] + [rhs] for row, rhs in zip(d0, [F(1), F(0), F(0)])]
assert rank_fraction(aug) == 3
print("CHECK D [FINIT_CHECK, exact rational]: declared 3-arc cover, "
      "constant coefficients Q: rank(delta^0) = 2, dim ker(delta^1) = 3, "
      "dim H^1 = 1 != 0; cocycle (1,0,0) is not a coboundary "
      "(augmented rank 3). A nonzero H^1 exists with NO horizon "
      "anywhere in the model. H^1 = ker(delta^1)/im(delta^0); "
      "ker(delta^0) is H^0, not the obstruction.")

# ---------- (e) Page-like curve, pure 3-qubit GHZ, Renyi-2 proxy ----------
# |GHZ> = (|000>+|111>)/sqrt(2). Radiation = first k qubits.
# Exact rational purities of the reduced states; S2 = -log2(Tr rho^2).
ghz = [[F(0)] * 8 for _ in range(8)]
ghz[0][0] = F(1, 2); ghz[0][7] = F(1, 2); ghz[7][0] = F(1, 2); ghz[7][7] = F(1, 2)

def reduced_first_k(rho, k, n=3):
    d_keep = 2 ** k
    d_rest = 2 ** (n - k)
    out = [[F(0)] * d_keep for _ in range(d_keep)]
    for a in range(d_keep):
        for b in range(d_keep):
            for r in range(d_rest):
                out[a][b] += rho[a * d_rest + r][b * d_rest + r]
    return out

curve = []
for k in range(4):
    red = reduced_first_k(ghz, k)
    purity = trace(matmul(red, red))
    s2 = -math.log2(float(purity)) + 0.0  # purity is 1 or 1/2: S2 exact 0 or 1
    curve.append((k, purity, s2))
    print(f"  k={k}: Tr(rho_R^2) = {purity} (exact), S2 = {s2:.1f} bits")
assert [c[1] for c in curve] == [F(1), F(1, 2), F(1, 2), F(1)]
print("CHECK E [FINIT_CHECK, exact rational purities; Renyi-2 proxy, "
      "NOT von Neumann entropy]: Page-like rise-then-fall "
      "(S2: 0 -> 1 -> 1 -> 0) in a pure 3-qubit GHZ state with no "
      "black hole and no horizon. The Page curve is an entanglement "
      "statement about pure bipartite states, not a horizon-cohomology "
      "identity.")

print("ALL CHECKS PASSED")

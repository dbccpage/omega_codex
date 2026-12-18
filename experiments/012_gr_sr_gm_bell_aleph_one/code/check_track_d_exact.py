#!/usr/bin/env python3
"""Exact checker for Track D (experiments/012_gr_sr_gm_bell_aleph_one/paper.md).

Intended repo path:
    experiments/012_gr_sr_gm_bell_aleph_one/code/check_track_d_exact.py
(that experiment directory currently contains paper.md and docs/ only;
code/ is a new directory, no existing layout convention to match).

Evidence class: finite exact arithmetic witnesses / exhaustive finite
checks over the rationals. This verifies the displayed rational numbers
and finite constructions in the paper; it does not prove the paper's
general theorems, and it is not Lean/kernel verification.

Discipline:
  * Fraction arithmetic only. No float ever enters a check: inputs are
    constructed through F(), which rejects float/bool/str, and this
    file AST-scans itself for float/complex literals, `assert`
    statements (strippable under -O), and non-allowlisted imports.
  * Fail-closed: every check raises CheckFailure on mismatch; main()
    exits 1 on any failure, 2 on bad usage. Singular matrices, zero
    affine slopes, non-square radicands, and out-of-domain parameters
    raise instead of returning a default.
  * Mutation / negative controls run on every invocation: each mutated
    claim must be detected (predicate False or exception). A mutation
    that passes is itself a failure of this checker.
"""

import ast
import sys
from fractions import Fraction
from math import isqrt

ALLOWED_IMPORTS = {"ast", "sys", "fractions", "math"}


class CheckFailure(Exception):
    pass


CHECKS = 0
MUTATIONS = 0
SECTION_COUNTS = []
_section = None
_section_start = 0


def F(a, b=1):
    """Exact rational constructor; rejects float/bool/str inputs."""
    for v in (a, b):
        if isinstance(v, bool) or not isinstance(v, (int, Fraction)):
            raise CheckFailure(f"non-exact input rejected: {v!r}")
    if b == 0:
        raise CheckFailure("zero denominator")
    return Fraction(a) / Fraction(b)


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if cond is not True:
        raise CheckFailure(f"FAILED: {label}")
    return True


def eq(got, want, label):
    return check(got == want, f"{label}: got {got!r}, want {want!r}")


def section(name):
    global _section, _section_start
    if _section is not None:
        SECTION_COUNTS.append((_section, CHECKS - _section_start))
    _section = name
    _section_start = CHECKS
    print(f"== {name} ==")


# ---------------------------------------------------------------- matrices
def mat(rows):
    return tuple(tuple(F(x) if not isinstance(x, Fraction) else x
                       for x in row) for row in rows)


def mmul(A, B):
    if len(A[0]) != len(B):
        raise CheckFailure("matrix shape mismatch in product")
    return tuple(
        tuple(sum((A[i][k] * B[k][j] for k in range(len(B))), F(0))
              for j in range(len(B[0])))
        for i in range(len(A)))


def mvec(A, v):
    if len(A[0]) != len(v):
        raise CheckFailure("matrix/vector shape mismatch")
    return tuple(sum((A[i][k] * v[k] for k in range(len(v))), F(0))
                 for i in range(len(A)))


def transpose(A):
    return tuple(tuple(A[i][j] for i in range(len(A)))
                 for j in range(len(A[0])))


def det(A):
    """Exact determinant by fraction Gaussian elimination; fail-closed."""
    n = len(A)
    if any(len(row) != n for row in A):
        raise CheckFailure("det of non-square matrix")
    M = [list(row) for row in A]
    out = F(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            out = -out
        out *= M[c][c]
        for r in range(c + 1, n):
            factor = M[r][c] / M[c][c]
            for k in range(c, n):
                M[r][k] -= factor * M[c][k]
    return out


def inverse(A):
    """Exact inverse by Gauss-Jordan; singular input raises."""
    n = len(A)
    if any(len(row) != n for row in A):
        raise CheckFailure("inverse of non-square matrix")
    M = [list(A[i]) + [F(1) if i == j else F(0) for j in range(n)]
         for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            raise CheckFailure("singular matrix has no inverse")
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                factor = M[r][c]
                M[r] = [x - factor * y for x, y in zip(M[r], M[c])]
    return tuple(tuple(row[n:]) for row in M)


def quad(A, v):
    w = mvec(A, v)
    return sum((v[i] * w[i] for i in range(len(v))), F(0))


def dot(u, v):
    return sum((u[i] * v[i] for i in range(len(u))), F(0))


def sqrt_exact(q):
    """Exact rational square root; non-square radicand raises."""
    if not isinstance(q, Fraction) or q < 0:
        raise CheckFailure(f"sqrt_exact domain: {q!r}")
    rn, rd = isqrt(q.numerator), isqrt(q.denominator)
    if rn * rn != q.numerator or rd * rd != q.denominator:
        raise CheckFailure(f"radicand is not an exact rational square: {q}")
    return Fraction(rn, rd)


# ------------------------------------------------- 1. hidden null (CM-P-03)
def hidden_null(b45):
    """Joint Schur residual block for the CM-P-03 data, given B45."""
    B_A = mat([[9, 0], [0, 16]])
    u4 = (F(9), F(16))
    u5 = (F(9), F(-16))
    inv = inverse(B_A)
    pred45 = dot(u4, mvec(inv, u5))
    return B_A, u4, u5, inv, pred45, (
        (F(25) - quad(inv, u4), b45 - pred45),
        (b45 - pred45, F(25) - quad(inv, u5)))


def check_hidden_null():
    section("hidden null cross-residual (CM-P-03)")
    B_A, u4, u5, inv, pred45, resid = hidden_null(F(-6))
    eq(inv, mat([[F(1, 9), 0], [0, F(1, 16)]]), "B_A^-1 = diag(1/9,1/16)")
    eq(quad(inv, u4), F(25), "u4^T B_A^-1 u4 = 25")
    eq(quad(inv, u5), F(25), "u5^T B_A^-1 u5 = 25")
    eq(pred45, F(-7), "predicted cross entry u4^T B_A^-1 u5 = -7")
    # Individual residuals vanish: each new ship alone looks redundant.
    eq(resid[0][0], F(0), "individual Schur residual ship 4 = 0")
    eq(resid[1][1], F(0), "individual Schur residual ship 5 = 0")
    # Jointly the cross-residual is 1 (actual B45=-6 vs predicted -7).
    eq(resid, mat([[0, 1], [1, 0]]), "joint residual block [[0,1],[1,0]]")
    eq(det(resid), F(-1), "det joint residual = -1")
    eq(resid[0][0] + resid[1][1], F(0), "trace joint residual = 0")
    # Indefinite: both signs attained, so not PSD despite zero diagonal.
    eq(quad(resid, (F(1), F(1))), F(2), "residual quad (1,1) = +2")
    eq(quad(resid, (F(1), F(-1))), F(-2), "residual quad (1,-1) = -2")
    # Extended tables: individually singular, jointly det = det(B_A)*(-1).
    ext4 = mat([[9, 0, 9], [0, 16, 16], [9, 16, 25]])
    ext5 = mat([[9, 0, 9], [0, 16, -16], [9, -16, 25]])
    eq(det(ext4), F(0), "det extended with ship 4 alone = 0")
    eq(det(ext5), F(0), "det extended with ship 5 alone = 0")
    ext45 = mat([[9, 0, 9, 9], [0, 16, 16, -16],
                 [9, 16, 25, -6], [9, -16, -6, 25]])
    eq(det(ext45), F(-144), "det jointly extended table = -144")
    eq(det(ext45), det(B_A) * det(resid),
       "det extended = det(B_A) * det(joint residual)")


# ------------------------------------------- 2. Gram reference congruence
def gram_from_sq(sq, o):
    """B^(o) over indices != o from a squared-distance table sq[i][j]."""
    idx = [i for i in range(len(sq)) if i != o]
    return tuple(tuple((sq[o][i] + sq[o][j] - sq[i][j]) / F(2)
                       for j in idx) for i in idx)


def recovered_sq(B, pos):
    """D^2 between the two non-reference ships, B_ii + B_jj - 2 B_ij."""
    i, j = pos
    return B[i][i] + B[j][j] - F(2) * B[i][j]


def check_gram_congruence():
    section("Gram reference congruence (T-P-05)")
    # Paper's congruence matrix for o=0 -> o'=1 (0-based), old order
    # (1,2), new order (0,2): first column -e_{o'}, then e_i - e_{o'}.
    M = mat([[-1, -1], [0, 1]])
    eq(det(M), F(-1), "det M = -1")
    cases = [
        # (squared distances, label) -- (3,4,5) triangle: D = 3,4,5
        (mat([[0, 9, 16], [9, 0, 25], [16, 25, 0]]), "3-4-5"),
        # non-right rational example: points (0,0),(2,1),(5,3)
        (mat([[0, 5, 34], [5, 0, 13], [34, 13, 0]]), "generic"),
    ]
    for sq, label in cases:
        B0 = gram_from_sq(sq, 0)
        B1 = gram_from_sq(sq, 1)
        eq(mmul(transpose(M), mmul(B0, M)), B1,
           f"{label}: B^(1) = M^T B^(0) M")
        eq(det(B1), det(B0), f"{label}: det reference-invariant")
        check(B1 != B0, f"{label}: B itself is not reference-invariant")
        # Every recovered squared distance agrees across references.
        eq(recovered_sq(B0, (0, 1)), sq[1][2],
           f"{label}: D12^2 recovered from B^(0)")
        eq(recovered_sq(B1, (0, 1)), sq[0][2],
           f"{label}: D02^2 recovered from B^(1)")
        eq(B0[0][0], sq[0][1], f"{label}: B^(0)_11 = D01^2 (D_ii=0)")
    eq(gram_from_sq(cases[0][0], 0), mat([[9, 0], [0, 16]]),
       "3-4-5: B^(0) = diag(9,16)")
    eq(gram_from_sq(cases[0][0], 1), mat([[9, 9], [9, 25]]),
       "3-4-5: B^(1) = [[9,9],[9,25]]")
    # Heron form 4 det B = (a+b+c)(a+b-c)(a+c-b)(b+c-a), sign cases.
    for (a, b, c, want_det) in [(3, 4, 5, F(144)), (1, 2, 3, F(0)),
                                (1, 1, 3, F(-45, 4)), (0, 4, 4, F(0))]:
        sq = mat([[0, a * a, b * b], [a * a, 0, c * c],
                  [b * b, c * c, 0]])
        B = gram_from_sq(sq, 0)
        heron = F(a + b + c) * F(a + b - c) * F(a + c - b) * F(b + c - a)
        eq(F(4) * det(B), heron, f"Heron 4det for ({a},{b},{c})")
        eq(det(B), want_det, f"det B for ({a},{b},{c}) = {want_det}")


# --------------------------------------------- 3. Schur residual signs
def schur_residual(B_A, u, bkk):
    return bkk - quad(inverse(B_A), u)


def check_schur_signs():
    section("Schur residuals: positive / zero / negative")
    B_A = mat([[9, 0], [0, 16]])
    u = (F(9), F(16))
    eq(quad(inverse(B_A), u), F(25), "u^T B_A^-1 u = 25")
    for bkk, want in [(26, F(1)), (25, F(0)), (24, F(-1))]:
        rho = schur_residual(B_A, u, F(bkk))
        eq(rho, want, f"B_kk={bkk} gives rho={want}")
        ext = mat([[9, 0, 9], [0, 16, 16], [9, 16, bkk]])
        eq(det(ext), det(B_A) * rho,
           f"B_kk={bkk}: det extended = det(B_A)*rho")
    check(schur_residual(B_A, u, F(26)) > 0, "rho>0: gains positive comp.")
    check(schur_residual(B_A, u, F(25)) == 0, "rho=0: singular extension")
    check(schur_residual(B_A, u, F(24)) < 0, "rho<0: gains negative comp.")


# ------------------------------------------------------- 4. EXP-11 rotations
PX = mat([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
PY = mat([[0, 0, 1], [0, 1, 0], [-1, 0, 0]])
EX, EY, EZ = (F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1))
NEG_EY = (F(0), F(-1), F(0))


def check_rotations():
    section("EXP-11 active right-handed rotations")
    ident = mat([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    for name, P in [("Px", PX), ("Py", PY)]:
        eq(mmul(transpose(P), P), ident, f"{name}^T {name} = I")
        eq(det(P), F(1), f"det {name} = +1")
    eq(mvec(PX, EZ), NEG_EY, "Px ez = -ey")
    eq(mvec(PY, EZ), EX, "Py ez = +ex")
    eq(mvec(mmul(PY, PX), EZ), NEG_EY, "PyPx ez = -ey")
    eq(mvec(mmul(PX, PY), EZ), EX, "PxPy ez = +ex")
    check(mmul(PY, PX) != mmul(PX, PY), "PyPx != PxPy as matrices")
    comm = tuple(tuple(mmul(PY, PX)[i][j] - mmul(PX, PY)[i][j]
                       for j in range(3)) for i in range(3))
    check(any(x != 0 for row in comm for x in row),
          "commutator [Py,Px] nonzero")
    # Scalar record c.n with c=ez collides; one extra scalar separates.
    eq(dot(EZ, NEG_EY), F(0), "ez . (PyPx ez) = 0")
    eq(dot(EZ, EX), F(0), "ez . (PxPy ez) = 0")
    eq(dot(EX, NEG_EY), F(0), "ex . (PyPx ez) = 0")
    eq(dot(EX, EX), F(1), "ex . (PxPy ez) = 1 (separates)")


# ------------------------------------- 5. reciprocal vs inverse signal maps
def signal_maps(v, b):
    """Centered-gauge F_AB, F_BA, F_AB^-1 at exact-square radicands.

    F_AB(e) = gamma e + sqrt((gamma^2-1) e^2 + b^2), F_BA same form on
    the other clock, F_AB^-1(y) = gamma y - sqrt((gamma^2-1) y^2 + b^2).
    gamma is supplied rationally and verified against gamma^2(1-v^2)=1
    by the caller; no square root of (1-v^2) is ever taken.
    """
    gamma = F(5, 4)
    if gamma * gamma * (F(1) - v * v) != 1:
        raise CheckFailure("gamma inconsistent with v")
    if b <= 0:
        raise CheckFailure("b>0 required (b=0 is the excluded cusp case)")

    def root(x):
        return sqrt_exact((gamma * gamma - F(1)) * x * x + b * b)

    return (lambda e: gamma * e + root(e),
            lambda t: gamma * t + root(t),
            lambda y: gamma * y - root(y),
            gamma)


def check_signal_maps():
    section("reciprocal vs inverse signal maps (T-SR-03)")
    v, b = F(3, 5), F(3)
    F_AB, F_BA, F_AB_inv, gamma = signal_maps(v, b)
    eq(gamma, F(5, 4), "gamma = 5/4")
    eq(gamma * gamma * (F(1) - v * v), F(1), "gamma^2 (1-v^2) = 1")
    # Paired identity LL'' = 36/25 at v=3/5, b=3.
    L = F(2) * b
    L2 = F(2) * v * v / b
    eq(L, F(6), "L(t_*) = 2b = 6")
    eq(L2, F(6, 25), "L''(t_*) = 2v^2/b = 6/25")
    eq(L * L2, F(36, 25), "L L'' = 36/25")
    eq(F(4) * v * v, F(36, 25), "4v^2 = 36/25")
    fprime_paired = gamma - (gamma * gamma - F(1)) / gamma
    eq(fprime_paired, F(1) / gamma, "F_AB'(e_*) = 1/gamma")
    eq(fprime_paired, F(4, 5), "F_AB'(e_*) = 4/5")
    eq(F(4) * (F(1) - fprime_paired * fprime_paired), F(36, 25),
       "4(1-F_AB'(e_*)^2) = 36/25")
    # Wrong-argument control value (midpoint derivative gamma): negative.
    eq(F(4) * (F(1) - gamma * gamma), F(-9, 4),
       "4(1-gamma^2) = -9/4 != LL'' (unpaired reading refuted)")
    # F_BA != F_AB^-1 witness at 0, centered gauge.
    eq(F_BA(F(0)), F(3), "F_BA(0) = +b = 3")
    eq(F_AB_inv(F(0)), F(-3), "F_AB^-1(0) = -b = -3")
    check(F_BA(F(0)) != F_AB_inv(F(0)), "F_BA != F_AB^-1 (witness y=0)")
    eq(F_BA(F(0)) - F_AB_inv(F(0)), F(2) * b, "gap at 0 is 2b = 6")
    # Immediate relay is F_BA o F_AB, not F_AB^-1 o F_AB.
    eq(F_AB(F(0)), F(3), "F_AB(0) = 3")
    eq(F_BA(F_AB(F(0))), F(15, 2), "relay F_BA(F_AB(0)) = 15/2")
    eq(F_AB_inv(F_AB(F(0))), F(0), "F_AB^-1(F_AB(0)) = 0")
    check(F_BA(F_AB(F(0))) != F_AB_inv(F_AB(F(0))),
          "relay != inverse composition (witness e=0)")
    # Reciprocal collinear k: beta=3/5 -> k=2, relay k=4, beta=15/17.
    beta = F(3, 5)
    k_sq = (F(1) + beta) / (F(1) - beta)
    eq(k_sq, F(4), "k^2 = (1+beta)/(1-beta) = 4")
    k = sqrt_exact(k_sq)
    eq(k, F(2), "k = 2 in both directions (reciprocal)")
    eq((k + F(1) / k) / F(2), gamma, "gamma = (k + 1/k)/2 = 5/4")
    eq(k * k, F(4), "two sequential relays: k_AC = 4")
    eq((F(16) - F(1)) / (F(16) + F(1)), F(15, 17),
       "beta_AC = (k_AC^2-1)/(k_AC^2+1) = 15/17")


# ------------------------------------------------- 6. Bell negativity values
def bell_signed_table(eta):
    """Signed weights on the 16 assignments (a0,a1,b0,b1) in {+-1}^4.

    m = number of satisfied PR constraints a0=b0, a0=b1, a1=b0, a1!=b1.
    Weight w3=(S+2)/32 if m=3, w1=(2-S)/32 if m=1, S=4*eta.
    Domain: eta in (1/2, 1]; outside it the negativity formula
    N*=eta-1/2 does not apply and this raises (fail-closed).
    """
    if not (F(1, 2) < eta <= F(1)):
        raise CheckFailure(f"eta outside (1/2,1]: {eta}")
    S = F(4) * eta
    w3, w1 = (S + F(2)) / F(32), (F(2) - S) / F(32)
    table = []
    for a0 in (1, -1):
        for a1 in (1, -1):
            for b0 in (1, -1):
                for b1 in (1, -1):
                    m = ((a0 == b0) + (a0 == b1) + (a1 == b0)
                         + (a1 != b1))
                    if m not in (1, 3):
                        raise CheckFailure(f"m not in {{1,3}}: {m}")
                    table.append(((a0, a1, b0, b1), w3 if m == 3 else w1))
    return S, w3, w1, table


def check_bell():
    section("Bell negativity 1/2, 1/4, 1/10 (T-Q-02)")
    # Deterministic CHSH values, exhaustive over the 16 assignments.
    for a0 in (1, -1):
        for a1 in (1, -1):
            for b0 in (1, -1):
                for b1 in (1, -1):
                    s = a0 * (b0 + b1) + a1 * (b0 - b1)
                    check(s in (2, -2), f"deterministic S=+-2, got {s}")
    for eta, want_S, want_w3, want_w1, want_N in [
            (F(1), F(4), F(3, 16), F(-1, 16), F(1, 2)),
            (F(3, 4), F(3), F(5, 32), F(-1, 32), F(1, 4)),
            (F(3, 5), F(12, 5), F(11, 80), F(-1, 80), F(1, 10))]:
        S, w3, w1, table = bell_signed_table(eta)
        eq(S, want_S, f"eta={eta}: S=4eta={want_S}")
        eq(w3, want_w3, f"eta={eta}: w3={want_w3}")
        eq(w1, want_w1, f"eta={eta}: w1={want_w1}")
        eq(len(table), 16, f"eta={eta}: 16 assignments")
        eq(sum((q for _, q in table), F(0)), F(1),
           f"eta={eta}: signed weights normalized")
        neg = sum((-q for _, q in table if q < 0), F(0))
        eq(neg, want_N, f"eta={eta}: negativity N={want_N}")
        eq(neg, eta - F(1, 2), f"eta={eta}: N = eta - 1/2")
        eq(neg, (S - F(2)) / F(4),
           f"eta={eta}: N attains lower bound (S-2)/4 (optimal)")
        eq(sum((abs(q) for _, q in table), F(0)), S / F(2),
           f"eta={eta}: ||q||_1 = S/2 = 1+2N")
        # Exact reproduction of the isotropic contextual tables:
        # correlators E_xy and zero single marginals, nonnegative cells.
        for x in (0, 1):
            for y in (0, 1):
                corr = sum((q * F(asg[x] * asg[2 + y])
                            for asg, q in table), F(0))
                want = -eta if (x, y) == (1, 1) else eta
                eq(corr, want, f"eta={eta}: E_{x}{y}={want}")
                for av in (1, -1):
                    for bv in (1, -1):
                        cell = sum((q for asg, q in table
                                    if asg[x] == av and asg[2 + y] == bv),
                                   F(0))
                        check(cell >= 0,
                              f"eta={eta}: cell p_{x}{y}({av},{bv})>=0")
                        eq(cell, (F(1) + want * F(av * bv)) / F(4),
                           f"eta={eta}: cell p_{x}{y}({av},{bv}) exact")
        for i in range(4):
            marg = sum((q * F(asg[i]) for asg, q in table), F(0))
            eq(marg, F(0), f"eta={eta}: marginal {i} = 0 (no-signaling)")


# ------------------------------------------ 7. affine / Farkas certificates
def aff_compose(g, f):
    """(a2,b2) o (a1,b1) = (a2 a1, a2 b1 + b2); zero slope raises."""
    if g[0] == 0 or f[0] == 0:
        raise CheckFailure("zero-slope affine map is not invertible")
    return (g[0] * f[0], g[0] * f[1] + g[1])


def aff_inverse(f):
    if f[0] == 0:
        raise CheckFailure("zero-slope affine map is not invertible")
    return (F(1) / f[0], -f[1] / f[0])


def aff_apply(f, x):
    return f[0] * x + f[1]


def check_affine_farkas():
    section("affine / Farkas certificates (OP-01 examples A-D)")
    ident = (F(1), F(0))
    # Example A: frames A1=t, A2=2t+1, A3=3t-1; f_ij = A_j o A_i^-1.
    A = [(F(1), F(0)), (F(2), F(1)), (F(3), F(-1))]
    want_f = {(0, 1): (F(2), F(1)), (1, 0): (F(1, 2), F(-1, 2)),
              (0, 2): (F(3), F(-1)), (2, 0): (F(1, 3), F(1, 3)),
              (1, 2): (F(3, 2), F(-5, 2)), (2, 1): (F(2, 3), F(5, 3))}
    f = {}
    for (i, j), want in want_f.items():
        f[(i, j)] = aff_compose(A[j], aff_inverse(A[i]))
        eq(f[(i, j)], want, f"f_{i+1}{j+1} = {want}")
    for (i, j) in want_f:
        eq(aff_compose(f[(j, i)], f[(i, j)]), ident,
           f"f_{j+1}{i+1} o f_{i+1}{j+1} = id")
    eq(aff_compose(f[(1, 2)], f[(0, 1)]), f[(0, 2)],
       "triangle: f23 o f12 = f13")
    # Widths: exact tube inverses W_ji = W_ij/|a_ij|, relay containment.
    W = {(0, 1): F(1, 4), (1, 0): F(1, 8), (0, 2): F(3, 4),
         (2, 0): F(1, 4), (1, 2): F(1, 3), (2, 1): F(2, 9)}
    for (i, j), wij in W.items():
        check(wij >= 0, f"W_{i+1}{j+1} >= 0")
        eq(W[(j, i)], wij / abs(f[(i, j)][0]),
           f"tube inverse W_{j+1}{i+1} = W_{i+1}{j+1}/|a_{i+1}{j+1}|")
    relay = abs(f[(1, 2)][0]) * W[(0, 1)] + W[(1, 2)]
    eq(relay, F(17, 24), "relay width L_1->2->3 = 17/24")
    check(relay <= W[(0, 2)], "containment: 17/24 <= W13=3/4")
    # Gauge: A_v o B with B=(2,5) gives R_v*2, 2 S_v... per (13):
    # R_v -> R_v alpha, S_v -> alpha S_v + beta... here B(t)=alpha t+beta
    # composed as A_v o B: slope R_v alpha, offset R_v beta + S_v.
    alpha, beta = F(2), F(5)
    for v in range(3):
        g = aff_compose(A[v], (alpha, beta))
        eq(g, (A[v][0] * alpha, A[v][0] * beta + A[v][1]),
           f"gauge action on A_{v+1}")
    # Example B: coherent four-cycle, holonomy identity.
    A4 = (F(1, 2), F(2))
    f12, f23 = f[(0, 1)], f[(1, 2)]
    f34 = aff_compose(A4, aff_inverse(A[2]))
    f14 = aff_compose(A4, aff_inverse(A[0]))
    eq(f34, (F(1, 6), F(13, 6)), "f34 = x/6 + 13/6")
    eq(f14, (F(1, 2), F(2)), "f14 = x/2 + 2")
    eq(aff_compose(f34, aff_compose(f23, f12)), f14,
       "four-cycle coherent: f34 o f23 o f12 = f14")
    eq(aff_compose(aff_inverse(f14),
                   aff_compose(f34, aff_compose(f23, f12))), ident,
       "four-cycle holonomy = id")
    relay4 = (abs(f34[0]) * (abs(f23[0]) * F(1, 4) + F(1, 3)) + F(1, 5))
    eq(relay4, F(229, 720), "relay width 1->2->3->4 = 229/720")
    check(relay4 <= F(1, 3), "containment: 229/720 <= W14=1/3")
    eq(aff_compose(A4, aff_inverse(A[1])), (F(1, 4), F(7, 4)),
       "missing center determined: f24 = x/4 + 7/4")
    # Example C: replace f14 by x/2+5/2; holonomy x-1, not identity.
    f14_hat = (F(1, 2), F(5, 2))
    eq(aff_inverse(f14_hat), (F(2), F(-5)), "f14_hat^-1 = 2x-5")
    hol = aff_compose(aff_inverse(f14_hat),
                      aff_compose(f34, aff_compose(f23, f12)))
    eq(hol, (F(1), F(-1)), "inconsistent four-cycle holonomy = x-1")
    check(hol != ident, "holonomy != id (slope product alone is 1)")
    eq(hol[0], F(1), "slope product = 1 yet cycle inconsistent")
    for x in (F(0), F(1), F(-7, 3)):
        eq(aff_apply(hol, x), x - F(1), f"holonomy({x}) = {x}-1")
    # Example D: Farkas certificate for relay-dominance violation.
    # Rows C W <= d in variables (x,y,z)=(W12,W23,W13):
    C = mat([[-1, 0, 0], [0, -1, 0], [0, 0, 1], [F(3, 2), 1, -1]])
    d = (F(-1, 4), F(-1, 3), F(2, 3), F(0))
    lam = (F(3, 2), F(1), F(1), F(1))
    check(all(x >= 0 for x in lam), "Farkas lambda >= 0")
    lamC = tuple(sum((lam[r] * C[r][j] for r in range(4)), F(0))
                 for j in range(3))
    eq(lamC, (F(0), F(0), F(0)), "lambda^T C = 0")
    lamd = dot(lam, d)
    eq(lamd, F(-1, 24), "lambda^T d = -1/24")
    check(lamd < 0, "lambda^T d < 0: system infeasible")
    eq(F(2, 3) - relay, F(-1, 24),
       "residual z - (3x/2+y) = -1/24 at z=2/3")
    check(F(3, 4) - relay > 0,
          "feasible side: z=3/4 satisfies containment (margin 1/24)")


# ------------------------------------------------------ mutation controls
def expect_detected(label, predicate):
    """A mutated claim must come out False or raise; else checker fails."""
    global MUTATIONS
    MUTATIONS += 1
    try:
        result = predicate()
    except CheckFailure:
        print(f"  mutation detected (raised): {label}")
        return
    if result is True:
        raise CheckFailure(f"MUTATION NOT DETECTED: {label}")
    print(f"  mutation detected (false):  {label}")


def check_mutations():
    section("mutation / negative controls")
    # Hidden null: B45 at the predicted -7 kills the cross-residual.
    expect_detected("B45=-7 (predicted) gives joint det -1",
                    lambda: det(hidden_null(F(-7))[5]) == F(-1))
    expect_detected("B45=-5 gives cross-residual 1",
                    lambda: hidden_null(F(-5))[5][0][1] == F(1))
    expect_detected("joint residual [[0,1],[1,0]] is PSD",
                    lambda: quad(mat([[0, 1], [1, 0]]),
                                 (F(1), F(-1))) >= 0)
    # Gram congruence with a wrong M (sign flip) must not reproduce B^(1).
    sq = mat([[0, 9, 16], [9, 0, 25], [16, 25, 0]])
    expect_detected("wrong-sign M still gives B^(1)",
                    lambda: mmul(transpose(mat([[1, -1], [0, 1]])),
                                 mmul(gram_from_sq(sq, 0),
                                      mat([[1, -1], [0, 1]])))
                    == gram_from_sq(sq, 1))
    expect_detected("B is reference-invariant",
                    lambda: gram_from_sq(sq, 0) == gram_from_sq(sq, 1))
    # Schur sign flips.
    B_A = mat([[9, 0], [0, 16]])
    expect_detected("B_kk=24 gives rho=+1",
                    lambda: schur_residual(B_A, (F(9), F(16)), F(24)) == 1)
    expect_detected("singular retained table inverts",
                    lambda: inverse(mat([[1, 2], [2, 4]])) is not None)
    # Rotations: passive (transpose) convention flips the outcomes.
    expect_detected("Px^T ez = -ey (passive convention)",
                    lambda: mvec(transpose(PX), EZ) == NEG_EY)
    expect_detected("Py^T ez = +ex (passive convention)",
                    lambda: mvec(transpose(PY), EZ) == EX)
    expect_detected("PyPx = PxPy (commuting rotations)",
                    lambda: mmul(PY, PX) == mmul(PX, PY))
    # Signal maps: reciprocal identified with inverse; wrong v; b=0.
    F_AB, F_BA, F_AB_inv, _ = signal_maps(F(3, 5), F(3))
    expect_detected("F_BA(0) = F_AB^-1(0)",
                    lambda: F_BA(F(0)) == F_AB_inv(F(0)))
    expect_detected("relay equals inverse composition at e=0",
                    lambda: F_BA(F_AB(F(0))) == F_AB_inv(F_AB(F(0))))
    expect_detected("LL'' = 4(1-gamma^2) (unpaired derivative)",
                    lambda: F(36, 25) == F(4) * (F(1) - F(25, 16)))
    expect_detected("b=0 admitted", lambda: signal_maps(F(3, 5), F(0)))
    expect_detected("v=4/5 with gamma=5/4 admitted",
                    lambda: signal_maps(F(4, 5), F(3)))
    expect_detected("sqrt of non-square 2 taken exactly",
                    lambda: sqrt_exact(F(2)) is not None)
    # Bell: wrong negativity, out-of-domain eta, sign-flipped weights.
    expect_detected("PR negativity = 1/4",
                    lambda: sum((-q for _, q in bell_signed_table(F(1))[3]
                                 if q < 0), F(0)) == F(1, 4))
    expect_detected("eta=2/5 uses N=eta-1/2",
                    lambda: bell_signed_table(F(2, 5)) is not None)
    expect_detected("eta=1/2 uses N=eta-1/2 formula branch",
                    lambda: bell_signed_table(F(1, 2)) is not None)
    expect_detected("eta=3/5 negativity = 1/4",
                    lambda: sum((-q for _, q in
                                 bell_signed_table(F(3, 5))[3]
                                 if q < 0), F(0)) == F(1, 4))
    # Affine/Farkas: perturbed multiplier, zero slope, coherent holonomy
    # claimed for the inconsistent cycle, feasible z claimed infeasible.
    C = mat([[-1, 0, 0], [0, -1, 0], [0, 0, 1], [F(3, 2), 1, -1]])
    d = (F(-1, 4), F(-1, 3), F(2, 3), F(0))
    bad_lam = (F(1), F(1), F(1), F(1))
    expect_detected("lambda=(1,1,1,1) is a Farkas certificate",
                    lambda: tuple(sum((bad_lam[r] * C[r][j]
                                       for r in range(4)), F(0))
                                  for j in range(3)) == (F(0),) * 3
                    and dot(bad_lam, d) < 0)
    expect_detected("negative Farkas multiplier admitted",
                    lambda: all(x >= 0 for x in (F(-3, 2), F(1), F(1),
                                                 F(1))))
    expect_detected("zero-slope affine map inverts",
                    lambda: aff_inverse((F(0), F(1))) is not None)
    expect_detected("inconsistent cycle holonomy = id",
                    lambda: aff_compose(
                        aff_inverse((F(1, 2), F(5, 2))),
                        (F(1, 2), F(2))) == (F(1), F(0)))
    expect_detected("z=3/4 violates containment",
                    lambda: F(3, 4) < F(17, 24))
    # Type discipline: floats / bools / strings never enter a check.
    expect_detected("float input accepted by F()",
                    lambda: F((1).__truediv__(2)) is not None)
    expect_detected("bool input accepted by F()",
                    lambda: F(True) is not None)
    expect_detected("str input accepted by F()",
                    lambda: F("1/2") is not None)


# ------------------------------------------------------------ self-scan
def self_scan():
    section("source discipline scan (no floats / assert / stray imports)")
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(
                node.value, (float, complex)):
            bad.append(f"float/complex literal at line {node.lineno}")
        elif isinstance(node, ast.Assert):
            bad.append(f"assert at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    bad.append(f"import {alias.name} line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                bad.append(f"from {node.module} line {node.lineno}")
    eq(bad, [], "no float literals, asserts, or non-allowlisted imports")


def main(argv):
    if argv:
        print(f"usage: {sys.argv[0]}  (no arguments)", file=sys.stderr)
        return 2
    try:
        self_scan()
        check_hidden_null()
        check_gram_congruence()
        check_schur_signs()
        check_rotations()
        check_signal_maps()
        check_bell()
        check_affine_farkas()
        check_mutations()
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        print(f"FAIL after {CHECKS} checks, {MUTATIONS} mutation controls",
              file=sys.stderr)
        return 1
    SECTION_COUNTS.append((_section, CHECKS - _section_start))
    print()
    for name, count in SECTION_COUNTS:
        print(f"  {count:4d}  {name}")
    print(f"PASS: {CHECKS} exact checks, "
          f"{MUTATIONS} mutation/negative controls detected")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

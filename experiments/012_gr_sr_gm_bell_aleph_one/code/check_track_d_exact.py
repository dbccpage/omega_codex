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
    Every helper boundary re-validates the exact-rational domain
    (int/Fraction entries only, normalized to Fraction; float, bool,
    str, and nested/non-sequence entries raise) and the shape domain
    (non-empty, rectangular, dimension-compatible; quad/det/inverse
    additionally square). No helper truncates, broadcasts, or indexes
    past a mismatched operand.
  * Fail-closed: every check raises CheckFailure on mismatch; main()
    exits 1 on any failure, 2 on bad usage. Singular matrices, zero
    affine slopes, non-square radicands, and out-of-domain parameters
    raise instead of returning a default.
  * Mutation / negative controls run on every invocation: each mutated
    claim must be detected (predicate exactly False or CheckFailure).
    A predicate returning True -- or any other value, truthy or not --
    is itself a failure of this checker, so an admission control such
    as "singular matrix inverts" cannot pass by returning an object.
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


def _exact(v, label):
    """One exact rational: int/Fraction only, normalized to Fraction.

    bool is rejected before the int test (bool subclasses int); float,
    complex, str, None, and containers all raise CheckFailure.
    """
    if isinstance(v, bool) or not isinstance(v, (int, Fraction)):
        raise CheckFailure(f"{label}: non-exact input rejected: {v!r}")
    return Fraction(v)


def _index(v, label, size):
    """One exact in-range index: plain int only (bool/float/str raise)."""
    if isinstance(v, bool) or not isinstance(v, int):
        raise CheckFailure(f"{label}: non-integer index rejected: {v!r}")
    if not 0 <= v < size:
        raise CheckFailure(f"{label}: index {v} out of range for size {size}")
    return v


def _vec(v, label, size=None):
    """Non-empty exact vector (tuple/list of int/Fraction) -> Fractions."""
    if isinstance(v, (str, bytes)) or not isinstance(v, (tuple, list)):
        raise CheckFailure(f"{label}: vector must be a tuple/list: {v!r}")
    if len(v) == 0:
        raise CheckFailure(f"{label}: empty vector rejected")
    if size is not None and len(v) != size:
        raise CheckFailure(
            f"{label}: vector length {len(v)} != required {size}")
    return tuple(_exact(x, f"{label}[{i}]") for i, x in enumerate(v))


def _mat(A, label, square=False):
    """Non-empty rectangular exact matrix -> tuple of tuples of Fraction.

    Empty matrices, empty rows, ragged rows, string/bytes rows, and
    non-exact entries raise; square=True also requires rows == cols.
    """
    if isinstance(A, (str, bytes)) or not isinstance(A, (tuple, list)):
        raise CheckFailure(f"{label}: matrix must be a tuple/list: {A!r}")
    if len(A) == 0:
        raise CheckFailure(f"{label}: empty matrix rejected")
    rows = []
    width = None
    for i, row in enumerate(A):
        if isinstance(row, (str, bytes)) or not isinstance(
                row, (tuple, list)):
            raise CheckFailure(
                f"{label}[{i}]: row must be a tuple/list: {row!r}")
        if len(row) == 0:
            raise CheckFailure(f"{label}[{i}]: empty row rejected")
        if width is None:
            width = len(row)
        elif len(row) != width:
            raise CheckFailure(
                f"{label}: ragged matrix, row 0 has {width} entries "
                f"but row {i} has {len(row)}")
        rows.append(tuple(_exact(x, f"{label}[{i}][{j}]")
                          for j, x in enumerate(row)))
    if square and len(rows) != width:
        raise CheckFailure(
            f"{label}: non-square matrix {len(rows)}x{width} rejected")
    return tuple(rows)


def F(a, b=1):
    """Exact rational constructor; rejects float/bool/str inputs."""
    num = _exact(a, "F numerator")
    den = _exact(b, "F denominator")
    if den == 0:
        raise CheckFailure("zero denominator")
    return num / den


def check(cond, label):
    global CHECKS
    if cond is not True:
        raise CheckFailure(f"FAILED: {label}")
    CHECKS += 1
    return True


def _reject_inexact(value, label):
    """eq() operands: exact scalars or tuples/lists thereof, nothing else.

    Without this, eq() would accept a float that happens to equal the
    wanted Fraction (float equality crosses the exact domain), and a
    bool equal to 0/1.
    """
    if isinstance(value, (tuple, list)):
        for i, item in enumerate(value):
            _reject_inexact(item, f"{label}[{i}]")
        return
    _exact(value, label)


def eq(got, want, label):
    _reject_inexact(got, f"{label} (got)")
    _reject_inexact(want, f"{label} (want)")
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
    """Exact matrix constructor: non-empty, rectangular, exact entries."""
    return _mat(rows, "mat")


def mmul(A, B):
    A = _mat(A, "mmul left")
    B = _mat(B, "mmul right")
    if len(A[0]) != len(B):
        raise CheckFailure(
            f"mmul: inner dimension mismatch {len(A)}x{len(A[0])} "
            f"times {len(B)}x{len(B[0])}")
    return tuple(
        tuple(sum((A[i][k] * B[k][j] for k in range(len(B))), F(0))
              for j in range(len(B[0])))
        for i in range(len(A)))


def mvec(A, v):
    A = _mat(A, "mvec matrix")
    v = _vec(v, "mvec vector")
    if len(A[0]) != len(v):
        raise CheckFailure(
            f"mvec: matrix/vector shape mismatch {len(A)}x{len(A[0])} "
            f"times length {len(v)}")
    return tuple(sum((A[i][k] * v[k] for k in range(len(v))), F(0))
                 for i in range(len(A)))


def transpose(A):
    A = _mat(A, "transpose")
    return tuple(tuple(A[i][j] for i in range(len(A)))
                 for j in range(len(A[0])))


def det(A):
    """Exact determinant by fraction Gaussian elimination; fail-closed."""
    A = _mat(A, "det", square=True)
    n = len(A)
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
    A = _mat(A, "inverse", square=True)
    n = len(A)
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
    """v^T A v; A must be square and match len(v) exactly."""
    A = _mat(A, "quad matrix", square=True)
    v = _vec(v, "quad vector", size=len(A))
    w = mvec(A, v)
    return sum((v[i] * w[i] for i in range(len(v))), F(0))


def dot(u, v):
    u = _vec(u, "dot left")
    v = _vec(v, "dot right")
    if len(u) != len(v):
        raise CheckFailure(
            f"dot: length mismatch {len(u)} vs {len(v)}")
    return sum((u[i] * v[i] for i in range(len(u))), F(0))


def sqrt_exact(q):
    """Exact rational square root; non-square radicand raises."""
    q = _exact(q, "sqrt_exact radicand")
    if q < 0:
        raise CheckFailure(f"sqrt_exact domain: {q!r}")
    rn, rd = isqrt(q.numerator), isqrt(q.denominator)
    if rn * rn != q.numerator or rd * rd != q.denominator:
        raise CheckFailure(f"radicand is not an exact rational square: {q}")
    return Fraction(rn, rd)


# ------------------------------------------------- 1. hidden null (CM-P-03)
def hidden_null(b45):
    """Joint Schur residual block for the CM-P-03 data, given B45."""
    b45 = _exact(b45, "hidden_null B45")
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
    sq = _mat(sq, "gram_from_sq table", square=True)
    if len(sq) < 2:
        raise CheckFailure("gram_from_sq: table needs at least 2 indices")
    o = _index(o, "gram_from_sq reference", len(sq))
    idx = [i for i in range(len(sq)) if i != o]
    return tuple(tuple((sq[o][i] + sq[o][j] - sq[i][j]) / F(2)
                       for j in idx) for i in idx)


def recovered_sq(B, pos):
    """D^2 between the two non-reference ships, B_ii + B_jj - 2 B_ij."""
    B = _mat(B, "recovered_sq Gram matrix", square=True)
    if isinstance(pos, (str, bytes)) or not isinstance(pos, (tuple, list)):
        raise CheckFailure(f"recovered_sq position must be a pair: {pos!r}")
    if len(pos) != 2:
        raise CheckFailure(
            f"recovered_sq position must have length 2, got {len(pos)}")
    i = _index(pos[0], "recovered_sq i", len(B))
    j = _index(pos[1], "recovered_sq j", len(B))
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
    B_A = _mat(B_A, "schur_residual retained table", square=True)
    u = _vec(u, "schur_residual u", size=len(B_A))
    bkk = _exact(bkk, "schur_residual B_kk")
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
    v = _exact(v, "signal_maps v")
    b = _exact(b, "signal_maps b")
    gamma = F(5, 4)
    if gamma * gamma * (F(1) - v * v) != 1:
        raise CheckFailure("gamma inconsistent with v")
    if b <= 0:
        raise CheckFailure("b>0 required (b=0 is the excluded cusp case)")

    def root(x):
        x = _exact(x, "signal map argument")
        return sqrt_exact((gamma * gamma - F(1)) * x * x + b * b)

    def f_ab(e):
        e = _exact(e, "F_AB argument")
        return gamma * e + root(e)

    def f_ba(t):
        t = _exact(t, "F_BA argument")
        return gamma * t + root(t)

    def f_ab_inv(y):
        y = _exact(y, "F_AB^-1 argument")
        return gamma * y - root(y)

    return f_ab, f_ba, f_ab_inv, gamma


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
    eta = _exact(eta, "bell_signed_table eta")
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
def _aff(f, label):
    """One affine pair (slope, offset), exact and of length exactly 2."""
    return _vec(f, label, size=2)


def aff_compose(g, f):
    """(a2,b2) o (a1,b1) = (a2 a1, a2 b1 + b2); zero slope raises."""
    g = _aff(g, "aff_compose outer")
    f = _aff(f, "aff_compose inner")
    if g[0] == 0 or f[0] == 0:
        raise CheckFailure("zero-slope affine map is not invertible")
    return (g[0] * f[0], g[0] * f[1] + g[1])


def aff_inverse(f):
    f = _aff(f, "aff_inverse")
    if f[0] == 0:
        raise CheckFailure("zero-slope affine map is not invertible")
    return (F(1) / f[0], -f[1] / f[0])


def aff_apply(f, x):
    f = _aff(f, "aff_apply map")
    x = _exact(x, "aff_apply argument")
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
    lamC = mvec(transpose(C), lam)
    eq(lamC, (F(0), F(0), F(0)), "lambda^T C = 0")
    lamd = dot(lam, d)
    eq(lamd, F(-1, 24), "lambda^T d = -1/24")
    check(lamd < 0, "lambda^T d < 0: system infeasible")
    eq(F(2, 3) - relay, F(-1, 24),
       "residual z - (3x/2+y) = -1/24 at z=2/3")
    check(F(3, 4) - relay > 0,
          "feasible side: z=3/4 satisfies containment (margin 1/24)")


# --------------------------- 8. det margin / PSD zero-diagonal boundary
def check_margin_and_psd_boundary():
    section("det margin diag(N,1/N) / PSD zero-diagonal boundary")
    # |det| = 1 is not a robustness margin: diag(N, 1/N) has det 1 for
    # every N, yet subtracting 1/N from the (2,2) entry -- a
    # perturbation shrinking as N grows -- makes it singular.
    for n in (2, 10, 100, 1000):
        a = mat([[n, 0], [0, F(1, n)]])
        eq(det(a), F(1), f"det diag({n},1/{n}) = 1")
        eq(inverse(a), mat([[F(1, n), 0], [0, n]]),
           f"inverse diag({n},1/{n}) = diag(1/{n},{n})")
        perturbed = mat([[n, 0], [0, F(1, n) - F(1, n)]])
        eq(det(perturbed), F(0),
           f"diag({n},1/{n}) minus 1/{n} at (2,2) is singular")
    check(F(1, 1000) < F(1, 100) < F(1, 10) < F(1, 2),
          "singularizing perturbation 1/N shrinks as N grows")
    # Zero diagonal does not certify PSD: [[0,1],[1,0]] is indefinite.
    resid = mat([[0, 1], [1, 0]])
    eq(quad(resid, (F(1), F(-1))), F(-2),
       "zero-diag [[0,1],[1,0]] quad (1,-1) = -2")
    eq(quad(resid, (F(1), F(1))), F(2),
       "zero-diag [[0,1],[1,0]] quad (1,1) = +2")
    check(quad(resid, (F(1), F(-1))) < 0 < quad(resid, (F(1), F(1))),
          "zero-diag [[0,1],[1,0]] takes both signs, not PSD")
    # With a zero diagonal entry, PSD forces the cross entry to 0
    # (instance): [[0,c],[c,1]] with c != 0 has quad(-1/c, 1) = -1,
    # while c = 0 gives quad(x,y) = y^2 on the sampled vectors.
    for c in (F(1), F(1, 2), F(-1, 3)):
        eq(quad(mat([[0, c], [c, 1]]), (F(-1) / c, F(1))), F(-1),
           f"[[0,{c}],[{c},1]] quad (-1/c,1) = -1, not PSD")
    psd0 = mat([[0, 0], [0, 1]])
    eq(det(psd0), F(0), "det [[0,0],[0,1]] = 0")
    for v in ((F(1), F(0)), (F(1), F(1)), (F(-3), F(2)), (F(5), F(-1))):
        eq(quad(psd0, v), v[1] * v[1],
           f"[[0,0],[0,1]] quad {v} = y^2 >= 0")


# ------------------------------------------- 9. helper boundary positives
def _is_detected(result):
    """Detection means exactly False; True/None/0/objects do not count."""
    return result is False


def check_helper_boundaries():
    section("helper boundaries: rectangular shapes, int normalization")
    # Rectangular (non-square) shapes are legitimate where defined.
    rect = mat([[1, 2, 3], [4, 5, 6]])
    eq(transpose(rect), mat([[1, 4], [2, 5], [3, 6]]),
       "transpose of 2x3 is 3x2")
    eq(transpose(transpose(rect)), rect, "transpose is an involution")
    eq(mmul(rect, mat([[1], [0], [F(-1)]])), mat([[-2], [-2]]),
       "2x3 times 3x1 product")
    eq(mvec(rect, (F(1), F(0), F(-1))), (F(-2), F(-2)),
       "2x3 matrix times length-3 vector")
    eq(dot((1, 2, 3), (F(1, 2), F(1), F(-1))), F(-1, 2),
       "dot accepts int entries, exact result")
    eq(quad(mat([[2, 1], [1, 2]]), (1, F(-1))), F(2),
       "quad of square matrix, int vector entry")
    eq(det(mat([[F(3, 2)]])), F(3, 2), "det of 1x1")
    eq(inverse(mat([[2]])), mat([[F(1, 2)]]), "inverse of 1x1")
    eq(sqrt_exact(4), F(2), "sqrt_exact accepts exact int radicand")
    eq(sqrt_exact(F(0)), F(0), "sqrt_exact(0) = 0")
    eq(F(F(3, 2), F(1, 2)), F(3), "F accepts Fraction numerator/denominator")
    eq(1, F(1), "eq accepts exact int against Fraction")
    # Int entries are normalized to Fraction at every boundary.
    check(type(mat([[1]])[0][0]) is Fraction, "mat normalizes int entry")
    check(type(dot((1,), (2,))) is Fraction, "dot returns Fraction")
    check(type(mmul([[1]], [[2]])[0][0]) is Fraction,
          "mmul normalizes int entries")
    check(type(transpose([[1]])[0][0]) is Fraction,
          "transpose normalizes int entry")
    check(type(det([[2]])) is Fraction, "det returns Fraction")
    check(type(quad([[2]], (3,))) is Fraction, "quad returns Fraction")
    # The mutation harness itself: only exactly False is detection.
    check(_is_detected(False) is True, "harness: False is detected")
    check(_is_detected(True) is False, "harness: True is not detected")
    check(_is_detected(None) is False, "harness: None is not detected")
    check(_is_detected(0) is False, "harness: 0 is not detected")
    check(_is_detected((F(1),)) is False,
          "harness: returned object is not detected")


# ------------------------------------------------------ mutation controls
def expect_detected(label, predicate):
    """A mutated claim must come out exactly False or raise CheckFailure.

    Any other return value (True, None, 0, a matrix, a table) means the
    mutated/admitted claim went through and this checker itself fails.
    A non-CheckFailure exception (IndexError, TypeError, ...) is also a
    checker failure: boundaries must reject cleanly, not crash.
    """
    global MUTATIONS
    MUTATIONS += 1
    try:
        result = predicate()
    except CheckFailure:
        print(f"  mutation detected (raised): {label}")
        return
    except Exception as exc:
        raise CheckFailure(
            f"MUTATION RAISED {type(exc).__name__}, not CheckFailure: "
            f"{label}: {exc}")
    if not _is_detected(result):
        raise CheckFailure(
            f"MUTATION NOT DETECTED: {label} (predicate returned "
            f"{result!r}, not False)")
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
    # Det margin / PSD zero-diagonal boundary mutations.
    expect_detected("det diag(10,1/10) = 10",
                    lambda: det(mat([[10, 0], [0, F(1, 10)]])) == F(10))
    expect_detected("perturbed diag(10,0) inverts",
                    lambda: inverse(mat([[10, 0], [0, 0]])) is not None)
    expect_detected("[[0,1/2],[1/2,1]] is PSD",
                    lambda: quad(mat([[0, F(1, 2)], [F(1, 2), 1]]),
                                 (F(-2), F(1))) >= 0)
    expect_detected("[[0,0],[0,1]] quad (1,1) = 0",
                    lambda: quad(mat([[0, 0], [0, 1]]),
                                 (F(1), F(1))) == F(0))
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
                    lambda: schur_residual(B_A, (F(9), F(16)), F(24))
                    == F(1))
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
    F_AB, F_BA, F_AB_inv, gamma = signal_maps(F(3, 5), F(3))
    expect_detected("F_BA(0) = F_AB^-1(0)",
                    lambda: F_BA(F(0)) == F_AB_inv(F(0)))
    expect_detected("relay equals inverse composition at e=0",
                    lambda: F_BA(F_AB(F(0))) == F_AB_inv(F_AB(F(0))))
    # LL'' recomputed from the paired data, gamma from signal_maps:
    # the unpaired (midpoint-derivative) reading must not reproduce it.
    expect_detected("LL'' = 4(1-gamma^2) (unpaired derivative)",
                    lambda: (F(2) * F(3)) * (F(2) * F(9, 25) / F(3))
                    == F(4) * (F(1) - gamma * gamma))
    expect_detected("b=0 admitted",
                    lambda: signal_maps(F(3, 5), F(0)) is not None)
    expect_detected("v=4/5 with gamma=5/4 admitted",
                    lambda: signal_maps(F(4, 5), F(3)) is not None)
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
                    lambda: mvec(transpose(C), bad_lam) == (F(0),) * 3
                    and dot(bad_lam, d) < 0)
    # Full Farkas predicate (lambda>=0, lambda^T C=0, lambda^T d<0)
    # with the sign of the first multiplier flipped.
    neg_lam = (F(-3, 2), F(1), F(1), F(1))
    expect_detected("negative Farkas multiplier is a certificate",
                    lambda: all(x >= 0 for x in neg_lam)
                    and mvec(transpose(C), neg_lam) == (F(0),) * 3
                    and dot(neg_lam, d) < 0)
    expect_detected("zero-slope affine map inverts",
                    lambda: aff_inverse((F(0), F(1))) is not None)
    # Holonomy recomputed through the actual frame maps, not literals:
    frames = [(F(1), F(0)), (F(2), F(1)), (F(3), F(-1)),
              (F(1, 2), F(2))]
    chain = aff_compose(
        aff_compose(frames[3], aff_inverse(frames[2])),
        aff_compose(aff_compose(frames[2], aff_inverse(frames[1])),
                    aff_compose(frames[1], aff_inverse(frames[0]))))
    expect_detected("inconsistent cycle holonomy = id",
                    lambda: aff_compose(aff_inverse((F(1, 2), F(5, 2))),
                                        chain) == (F(1), F(0)))
    # Relay width recomputed from the actual f23 slope and tube widths.
    f23_slope = aff_compose(frames[2], aff_inverse(frames[1]))[0]
    relay = abs(f23_slope) * F(1, 4) + F(1, 3)
    expect_detected("z=3/4 violates containment",
                    lambda: F(3, 4) < relay)
    # Type discipline: floats / bools / strings never enter a check.
    # (Float values are built by true division: this file contains no
    # float literal, per the self-scan.)
    half_float = (1).__truediv__(2)
    expect_detected("float input accepted by F()",
                    lambda: F(half_float) is not None)
    expect_detected("bool input accepted by F()",
                    lambda: F(True) is not None)
    expect_detected("str input accepted by F()",
                    lambda: F("1/2") is not None)
    expect_detected("zero denominator accepted by F()",
                    lambda: F(1, 0) is not None)
    expect_detected("float denominator accepted by F()",
                    lambda: F(1, half_float) is not None)

    # Exact-domain rejection at every helper boundary. Each template is
    # otherwise valid, so only the bad entry can trigger rejection;
    # the predicate is True exactly if the helper admits the value.
    domain_templates = [
        ("dot left entry", lambda bad: dot((bad,), (F(1),))),
        ("dot right entry", lambda bad: dot((F(1),), (bad,))),
        ("mmul left entry", lambda bad: mmul([[bad]], [[1]])),
        ("mmul right entry", lambda bad: mmul([[1]], [[bad]])),
        ("mvec matrix entry", lambda bad: mvec([[bad]], (F(1),))),
        ("mvec vector entry", lambda bad: mvec([[1]], (bad,))),
        ("transpose entry", lambda bad: transpose([[bad]])),
        ("quad matrix entry", lambda bad: quad([[bad]], (F(1),))),
        ("quad vector entry", lambda bad: quad([[1]], (bad,))),
        ("det entry", lambda bad: det([[bad]])),
        ("inverse entry", lambda bad: inverse([[bad]])),
        ("mat entry", lambda bad: mat([[bad]])),
        ("hidden_null B45", lambda bad: hidden_null(bad)),
        ("schur_residual B_kk",
         lambda bad: schur_residual(B_A, (F(9), F(16)), bad)),
        ("schur_residual u entry",
         lambda bad: schur_residual(B_A, (bad, F(16)), F(25))),
        ("gram_from_sq entry",
         lambda bad: gram_from_sq([[0, bad], [bad, 0]], 0)),
        ("recovered_sq entry",
         lambda bad: recovered_sq([[bad, 0], [0, 1]], (0, 1))),
        ("aff_inverse slope", lambda bad: aff_inverse((bad, F(0)))),
        ("aff_inverse offset", lambda bad: aff_inverse((F(1), bad))),
        ("aff_compose entry",
         lambda bad: aff_compose((bad, F(0)), (F(1), F(0)))),
        ("aff_apply map entry",
         lambda bad: aff_apply((bad, F(0)), F(1))),
        ("aff_apply argument",
         lambda bad: aff_apply((F(1), F(0)), bad)),
    ]
    for bad_name, bad in [("float", half_float), ("bool", True),
                          ("str", "1/2"), ("None", None),
                          ("nested tuple", (F(1),))]:
        for where, fn in domain_templates:
            expect_detected(
                f"{bad_name} accepted at {where}",
                lambda fn=fn, bad=bad: fn(bad) is not None)

    # In-domain float/bool values at scalar-parameter boundaries, where
    # a generic bad value might be rejected for a domain reason instead
    # of the type reason (eta=True is eta=1; v=float 3/5 is consistent
    # with gamma=5/4; b=float 3 is positive; argument 0.0 has an exact
    # square radicand).
    expect_detected("float eta=3/4 accepted by bell_signed_table",
                    lambda: bell_signed_table((3).__truediv__(4))
                    is not None)
    expect_detected("bool eta=True accepted by bell_signed_table",
                    lambda: bell_signed_table(True) is not None)
    expect_detected("str eta accepted by bell_signed_table",
                    lambda: bell_signed_table("3/4") is not None)
    expect_detected("eta=5/4 > 1 admitted",
                    lambda: bell_signed_table(F(5, 4)) is not None)
    expect_detected("float v=3/5 accepted by signal_maps",
                    lambda: signal_maps((3).__truediv__(5), F(3))
                    is not None)
    expect_detected("float b=3 accepted by signal_maps",
                    lambda: signal_maps(F(3, 5), (3).__truediv__(1))
                    is not None)
    expect_detected("bool b=True accepted by signal_maps",
                    lambda: signal_maps(F(3, 5), True) is not None)
    expect_detected("str b accepted by signal_maps",
                    lambda: signal_maps(F(3, 5), "3") is not None)
    expect_detected("negative b admitted by signal_maps",
                    lambda: signal_maps(F(3, 5), F(-3)) is not None)
    expect_detected("float argument accepted by F_AB",
                    lambda: F_AB((0).__truediv__(1)) is not None)
    expect_detected("bool argument accepted by F_BA",
                    lambda: F_BA(True) is not None)
    expect_detected("str argument accepted by F_AB^-1",
                    lambda: F_AB_inv("0") is not None)
    expect_detected("non-square radicand via F_AB(1) taken exactly",
                    lambda: F_AB(F(1)) is not None)

    # Invalid exact square roots: negative, non-square, and non-exact
    # radicands (float 4.0 / bool True would have exact roots if the
    # type boundary leaked).
    for label, radicand in [
            ("sqrt_exact(-1) admitted", F(-1)),
            ("sqrt_exact(-4) admitted", F(-4)),
            ("sqrt_exact(1/2) admitted", F(1, 2)),
            ("sqrt_exact(4/2=2) admitted", F(4, 2)),
            ("sqrt_exact(float 4) admitted", (4).__truediv__(1)),
            ("sqrt_exact(True) admitted", True),
            ("sqrt_exact(str) admitted", "4"),
            ("sqrt_exact(None) admitted", None),
            ("sqrt_exact(nested) admitted", (F(4),))]:
        expect_detected(label,
                        lambda radicand=radicand:
                        sqrt_exact(radicand) is not None)

    # Malformed shapes: empty, ragged, non-sequence, dimension and
    # squareness mismatches. Both truncation directions are covered
    # (longer left and longer right operand).
    ident2 = mat([[1, 0], [0, 1]])
    malformed = [
        ("mat([]) admitted", lambda: mat([])),
        ("mat([[]]) admitted", lambda: mat([[]])),
        ("mat ragged admitted", lambda: mat([[1], [1, 2]])),
        ("mat ragged (long first row) admitted",
         lambda: mat([[1, 2], [3]])),
        ("mat(str) admitted", lambda: mat("12")),
        ("mat str row admitted", lambda: mat(["12"])),
        ("mat scalar row admitted", lambda: mat([[1], 2])),
        ("mat(None) admitted", lambda: mat(None)),
        ("dot empty admitted", lambda: dot((), ())),
        ("dot length mismatch 2 vs 1 admitted",
         lambda: dot((F(1), F(2)), (F(1),))),
        ("dot length mismatch 1 vs 2 admitted",
         lambda: dot((F(1),), (F(1), F(2)))),
        ("dot str admitted", lambda: dot("12", (F(1), F(2)))),
        ("mmul empty left admitted", lambda: mmul([], [[1]])),
        ("mmul empty right admitted", lambda: mmul([[1]], [])),
        ("mmul empty row admitted", lambda: mmul([[]], [[1]])),
        ("mmul ragged left admitted",
         lambda: mmul([[1, 2], [3]], [[1], [1]])),
        ("mmul ragged right admitted",
         lambda: mmul([[1]], [[1, 2], [3]])),
        ("mmul inner mismatch 1x2 by 1x2 admitted",
         lambda: mmul([[1, 2]], [[1, 2]])),
        ("mmul inner mismatch 1x1 by 2x1 admitted",
         lambda: mmul([[1]], [[1], [2]])),
        ("mvec empty matrix admitted", lambda: mvec([], (F(1),))),
        ("mvec empty row/vector admitted", lambda: mvec([[]], ())),
        ("mvec mismatch 1x2 by len 1 admitted",
         lambda: mvec([[1, 2]], (F(1),))),
        ("mvec mismatch 1x1 by len 2 admitted",
         lambda: mvec([[1]], (F(1), F(2)))),
        ("mvec ragged admitted",
         lambda: mvec([[1, 2], [3]], (F(1), F(1)))),
        ("mvec str vector admitted", lambda: mvec([[1]], "1")),
        ("transpose empty admitted", lambda: transpose([])),
        ("transpose empty row admitted", lambda: transpose([[]])),
        ("transpose ragged admitted",
         lambda: transpose([[1], [1, 2]])),
        ("transpose str admitted", lambda: transpose("12")),
        ("quad empty admitted", lambda: quad([], ())),
        ("quad non-square 1x2 admitted",
         lambda: quad([[1, 2]], (F(1), F(2)))),
        ("quad non-square 2x1 admitted",
         lambda: quad([[1], [2]], (F(1),))),
        ("quad vector too short admitted",
         lambda: quad(ident2, (F(1),))),
        ("quad vector too long admitted",
         lambda: quad(ident2, (F(1), F(2), F(3)))),
        ("quad ragged admitted",
         lambda: quad([[1, 2], [3]], (F(1), F(1)))),
        ("det empty admitted", lambda: det([])),
        ("det empty row admitted", lambda: det([[]])),
        ("det non-square 1x2 admitted", lambda: det([[1, 2]])),
        ("det non-square 2x1 admitted", lambda: det([[1], [2]])),
        ("det ragged admitted", lambda: det([[1, 2], [3]])),
        ("inverse empty admitted", lambda: inverse([])),
        ("inverse empty row admitted", lambda: inverse([[]])),
        ("inverse non-square 1x2 admitted",
         lambda: inverse([[1, 2]])),
        ("inverse non-square 2x1 admitted",
         lambda: inverse([[1], [2]])),
        ("inverse ragged admitted", lambda: inverse([[1, 2], [3]])),
        ("inverse singular 1x1 zero admitted",
         lambda: inverse([[0]])),
        ("inverse singular 3x3 admitted",
         lambda: inverse([[1, 2, 3], [4, 5, 6], [7, 8, 9]])),
        ("schur_residual singular retained table admitted",
         lambda: schur_residual(mat([[1, 2], [2, 4]]),
                                (F(1), F(1)), F(1))),
        ("schur_residual non-square table admitted",
         lambda: schur_residual([[1, 2]], (F(1), F(2)), F(1))),
        ("schur_residual u wrong length admitted",
         lambda: schur_residual(B_A, (F(9),), F(25))),
        ("schur_residual u empty admitted",
         lambda: schur_residual(B_A, (), F(25))),
        ("gram_from_sq reference out of range admitted",
         lambda: gram_from_sq(sq, 3)),
        ("gram_from_sq negative reference admitted",
         lambda: gram_from_sq(sq, -1)),
        ("gram_from_sq bool reference admitted",
         lambda: gram_from_sq(sq, True)),
        ("gram_from_sq float reference admitted",
         lambda: gram_from_sq(sq, half_float)),
        ("gram_from_sq str reference admitted",
         lambda: gram_from_sq(sq, "0")),
        ("gram_from_sq ragged table admitted",
         lambda: gram_from_sq([[0, 1], [1]], 0)),
        ("gram_from_sq non-square table admitted",
         lambda: gram_from_sq([[0, 1]], 0)),
        ("gram_from_sq 1x1 table admitted",
         lambda: gram_from_sq([[0]], 0)),
        ("recovered_sq index out of range admitted",
         lambda: recovered_sq(ident2, (0, 2))),
        ("recovered_sq negative index admitted",
         lambda: recovered_sq(ident2, (-1, 0))),
        ("recovered_sq bool index admitted",
         lambda: recovered_sq(ident2, (True, 0))),
        ("recovered_sq short position admitted",
         lambda: recovered_sq(ident2, (0,))),
        ("recovered_sq long position admitted",
         lambda: recovered_sq(ident2, (0, 1, 0))),
        ("recovered_sq str position admitted",
         lambda: recovered_sq(ident2, "01")),
        ("recovered_sq non-square Gram admitted",
         lambda: recovered_sq([[1, 2]], (0, 1))),
        ("aff_inverse length-1 pair admitted",
         lambda: aff_inverse((F(1),))),
        ("aff_inverse length-3 pair admitted",
         lambda: aff_inverse((F(1), F(0), F(0)))),
        ("aff_inverse str pair admitted",
         lambda: aff_inverse("12")),
        ("aff_compose zero outer slope admitted",
         lambda: aff_compose((F(0), F(1)), (F(1), F(0)))),
        ("aff_compose zero inner slope admitted",
         lambda: aff_compose((F(1), F(0)), (F(0), F(1)))),
        ("aff_apply length-3 pair admitted",
         lambda: aff_apply((F(1), F(0), F(0)), F(1))),
    ]
    for label, fn in malformed:
        expect_detected(label, lambda fn=fn: fn() is not None)

    # The check predicates themselves reject cross-domain equality:
    # a float/bool/str that compares equal must not pass eq(), and
    # check() accepts exactly True, not truthy values.
    expect_detected("eq(float, Fraction) passes",
                    lambda: eq(half_float, F(1, 2), "mutation") is True)
    expect_detected("eq(bool, Fraction) passes",
                    lambda: eq(True, F(1), "mutation") is True)
    expect_detected("eq(str, Fraction) passes",
                    lambda: eq("1", F(1), "mutation") is True)
    expect_detected("eq nested float passes",
                    lambda: eq((half_float,), (F(1, 2),), "mutation")
                    is True)
    expect_detected("check(1) passes",
                    lambda: check(1, "mutation") is True)
    expect_detected("check(Fraction(1)) passes",
                    lambda: check(F(1), "mutation") is True)
    expect_detected("check(None) passes",
                    lambda: check(None, "mutation") is True)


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
    check(bad == [],
          f"no float literals, asserts, or non-allowlisted imports: {bad}")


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
        check_margin_and_psd_boundary()
        check_helper_boundaries()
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

#!/usr/bin/env python3
"""Exact checker for the linear projection core (Slice A, PO-000 addendum).

All arithmetic is exact: Gaussian rationals (pairs of `Fraction`).  No floats
are used anywhere.  Analytic statements (exponential bounds, operator/trace/HS norms,
sharpness limits, repeated-projection and tensor norm formulae) are
proved in the manuscript section and are NOT Lean theorems; this checker
verifies, exactly (no vacuous checks, no slack constants),

  * block identities for rational orthogonal projections and Hermitian H,
  * Taylor coefficients of D(t) = P exp(-itH) P - exp(-it PHP) P through t^4,
  * the sharp example H = X, P = diag(1,0), via alternating-series rational
    bounds for cos/sin (leakage, defect, repeated projection),
  * tensor-product leakage identities,
  * finite descent examples and counterexamples (sets, linear, algebra,
    graded, partial dynamics, joint report, greedy-vs-shortest separating),
  * negative controls: non-self-adjoint H, oblique P, non-respecting f.

Run:  python3 linear_projection_core.py     (exit 0 iff all checks pass)

Counts are reported separately by kind: `property` (seeded/exhaustive
instances of a universally quantified identity), `fixture` (one explicit
witness/counterexample), `control` (negative/malformed-input controls).
External/Lean results are never counted here: `external` stays 0 and
attempting to register one as a Python check fails closed.
"""
from fractions import Fraction
from itertools import combinations
import random
import sys

F = Fraction


def _exact_scalar(x, what="scalar"):
    """Only int/Fraction (never bool/float/str) enter exact arithmetic."""
    if isinstance(x, bool) or not isinstance(x, (int, F)):
        raise TypeError(f"{what} must be int or Fraction, got {type(x).__name__}")
    return F(x)


class G:
    """Gaussian rational."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = _exact_scalar(re, "real part")
        self.im = _exact_scalar(im, "imaginary part")

    def __add__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, G) else G(o)))

    def __mul__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.re * o.re - self.im * o.im,
                 self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return G(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def __eq__(self, o):
        if isinstance(o, G):
            return self.re == o.re and self.im == o.im
        if isinstance(o, bool) or not isinstance(o, (int, F)):
            return NotImplemented
        return self.re == o and self.im == 0

    def __repr__(self):
        # Fraction has no '+' format spec; repr must stay exact and
        # round-trippable: G(Fraction(1, 2), Fraction(-3, 4)).
        return f"G({self.re!r}, {self.im!r})"

    def __str__(self):
        sign = "+" if self.im >= 0 else "-"
        return f"({self.re}{sign}{abs(self.im)}i)"


ZERO, ONE, I = G(0), G(1), G(0, 1)


def shape(A, what="matrix"):
    """(rows, cols) of a nonempty rectangular matrix of G entries.

    Ragged, empty, or non-G input is malformed and raises; nothing is
    silently zip-truncated to a smaller dimension."""
    if not isinstance(A, (list, tuple)) or len(A) == 0:
        raise ValueError(f"{what}: empty or not a list of rows")
    cols = None
    for row in A:
        if not isinstance(row, (list, tuple)) or len(row) == 0:
            raise ValueError(f"{what}: empty or non-list row")
        if cols is None:
            cols = len(row)
        elif len(row) != cols:
            raise ValueError(f"{what}: ragged rows {cols} vs {len(row)}")
        for x in row:
            if not isinstance(x, G):
                raise TypeError(f"{what}: entry {x!r} is not G")
    return len(A), cols


def _same_shape(A, B, what):
    sa, sb = shape(A, what + " left"), shape(B, what + " right")
    if sa != sb:
        raise ValueError(f"{what}: dimension mismatch {sa} vs {sb}")
    return sa


def mat(rows):
    if not isinstance(rows, (list, tuple)) or len(rows) == 0:
        raise ValueError("mat: empty or not a list of rows")
    out = []
    cols = None
    for row in rows:
        if not isinstance(row, (list, tuple)) or len(row) == 0:
            raise ValueError("mat: empty or non-list row")
        if cols is None:
            cols = len(row)
        elif len(row) != cols:
            raise ValueError(f"mat: ragged rows {cols} vs {len(row)}")
        out.append([x if isinstance(x, G) else G(x) for x in row])
    return out


def _pos_int(n, what):
    if isinstance(n, bool) or not isinstance(n, int) or n <= 0:
        raise ValueError(f"{what} must be a positive int, got {n!r}")
    return n


def eye(n):
    _pos_int(n, "eye dimension")
    return mat([[1 if i == j else 0 for j in range(n)] for i in range(n)])


def zeros(n, m=None):
    _pos_int(n, "zeros rows")
    if m is not None:
        _pos_int(m, "zeros cols")
    return mat([[0] * (n if m is None else m) for _ in range(n)])


def madd(A, B):
    _same_shape(A, B, "madd")
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def msub(A, B):
    _same_shape(A, B, "msub")
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mscale(c, A):
    shape(A, "mscale")
    c = c if isinstance(c, G) else G(c)
    return [[c * a for a in row] for row in A]


def mmul(A, B):
    n, k = shape(A, "mmul left")
    k2, m = shape(B, "mmul right")
    if k != k2:
        raise ValueError(f"mmul: dimension mismatch {(n, k)} vs {(k2, m)}")
    return [[sum((A[i][t] * B[t][j] for t in range(k)), ZERO)
             for j in range(m)] for i in range(n)]


def dagger(A):
    n, m = shape(A, "dagger")
    return [[A[j][i].conj() for j in range(n)] for i in range(m)]


def mtrace(A):
    n, m = shape(A, "mtrace")
    if n != m:
        raise ValueError(f"mtrace: not square {(n, m)}")
    return sum((A[i][i] for i in range(n)), ZERO)


def hs2(A):
    """Squared Hilbert-Schmidt norm, exact Fraction."""
    shape(A, "hs2")
    return sum((a.abs2() for row in A for a in row), F(0))


def kron(A, B):
    shape(A, "kron left")
    shape(B, "kron right")
    return [[A[i][j] * B[p][q] for j in range(len(A[0])) for q in range(len(B[0]))]
            for i in range(len(A)) for p in range(len(B))]


def matvec(A, v):
    n, m = shape(A, "matvec")
    if not isinstance(v, (list, tuple)) or len(v) != m:
        raise ValueError(f"matvec: vector length {len(v) if hasattr(v, '__len__') else '?'} != {m}")
    for x in v:
        if not isinstance(x, G):
            raise TypeError(f"matvec: entry {x!r} is not G")
    return [sum((A[i][j] * v[j] for j in range(m)), ZERO) for i in range(n)]


def vec_norm2(v):
    if not isinstance(v, (list, tuple)) or len(v) == 0:
        raise ValueError("vec_norm2: empty vector")
    for x in v:
        if not isinstance(x, G):
            raise TypeError(f"vec_norm2: entry {x!r} is not G")
    return sum((x.abs2() for x in v), F(0))


def is_zero(A):
    shape(A, "is_zero")
    return all(a == ZERO for row in A for a in row)


COUNTS = {"property": 0, "fixture": 0, "control": 0, "external": 0}
_CURRENT_KIND = "fixture"


def _set_kind(kind):
    global _CURRENT_KIND
    if kind not in ("property", "fixture", "control"):
        raise ValueError(f"unknown check kind {kind!r}")
    _CURRENT_KIND = kind


def check(cond, msg, kind=None):
    """Register one executed exact check. Fail closed: a non-bool
    condition (truthy matrix/list/number) or an `external` registration
    (a Lean/external result is not a Python check) raises instead of
    counting as a pass."""
    kind = _CURRENT_KIND if kind is None else kind
    if kind == "external":
        raise ValueError("external/Lean results are not Python checks: " + msg)
    if kind not in COUNTS:
        raise ValueError(f"unknown check kind {kind!r}")
    if type(cond) is not bool:
        raise TypeError(f"check condition must be bool, got {type(cond).__name__}: {msg}")
    COUNTS[kind] += 1
    if not cond:
        raise AssertionError(msg)


def expect_raises(exc_types, fn, msg):
    """Negative control: passes (kind=control) iff fn() raises exc_types."""
    try:
        fn()
    except exc_types:
        COUNTS["control"] += 1  # counted only because the raise occurred
        return
    except Exception as e:  # wrong failure mode is a failure, not a pass
        raise AssertionError(f"{msg}: raised {type(e).__name__}, expected {exc_types}") from e
    raise AssertionError(f"{msg}: malformed input was accepted")


def rand_hermitian(rng, n):
    A = mat([[G(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(n)]
             for _ in range(n)])
    return mscale(G(F(1, 2)), madd(A, dagger(A)))


def rand_projection(rng, n):
    """Rank-one orthogonal projection v v^dagger / ||v||^2, v Gaussian rational."""
    while True:
        v = [G(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(n)]
        nv = vec_norm2(v)
        if nv > 0:
            break
    return [[v[i] * v[j].conj() * G(F(1, 1) / nv) for j in range(n)]
            for i in range(n)]


def blocks(P, H):
    n = len(P)
    Q = msub(eye(n), P)
    A = mmul(mmul(P, H), P)
    B = mmul(mmul(P, H), Q)
    Bd = mmul(mmul(Q, H), P)
    C = mmul(mmul(Q, H), Q)
    return Q, A, B, Bd, C


def test_block_identities():
    _set_kind("property")
    rng = random.Random(20261217)
    for trial in range(40):
        n = 2 + trial % 3
        H = rand_hermitian(rng, n)
        P = rand_projection(rng, n) if trial % 2 == 0 else mat(
            [[1 if i == j and i < n - 1 else 0 for j in range(n)]
             for i in range(n)])
        Q, A, B, Bd, C = blocks(P, H)
        check(mmul(P, P) == P and dagger(P) == P, "P orthogonal projection")
        check(mmul(Q, Q) == Q and is_zero(mmul(P, Q)) and is_zero(mmul(Q, P)),
              "Q complementary projection")
        check(dagger(B) == Bd, "(PHQ)^dagger = QHP")
        check(msub(mmul(P, H), mmul(H, P)) == msub(B, Bd), "[P,H] = PHQ - QHP")
        check(madd(madd(A, B), madd(Bd, C)) == H, "block decomposition")
        check(mmul(mmul(P, mmul(H, H)), P) == madd(mmul(A, A), mmul(B, Bd)),
              "PH^2P = (PHP)^2 + PHQHP")
        check(mmul(B, Bd) == mmul(dagger(Bd), Bd), "PHQHP = (QHP)^dagger(QHP)")
        check(mtrace(mmul(B, Bd)) == G(hs2(Bd)), "tr(PHQHP) = ||QHP||_HS^2")
        check(hs2(B) == hs2(Bd), "||PHQ||_HS = ||QHP||_HS")
        # PH^3P block expansion
        lhs = mmul(mmul(P, mmul(H, mmul(H, H))), P)
        rhs = madd(madd(mmul(mmul(A, A), A), mmul(mmul(A, B), Bd)),
                   madd(mmul(mmul(B, Bd), A), mmul(mmul(B, C), Bd)))
        check(lhs == rhs, "PH^3P = A^3 + ABB^d + BB^dA + BCB^d")
        # positivity form on rational vectors: x^d (BB^d) x = ||B^d x||^2
        x = [G(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(n)]
        BBd = mmul(B, Bd)
        quad = sum((x[i].conj() * matvec(BBd, x)[i] for i in range(n)), ZERO)
        check(quad == G(vec_norm2(matvec(Bd, x))), "x^d BB^d x = ||B^d x||^2 >= 0")
        # Taylor coefficients of D(t)
        def coeff(k):
            # [P(-iH)^k P - (-iA)^k P] / k!
            def power(M):
                R = eye(n)
                for _ in range(k):
                    R = mmul(R, M)
                return R
            fact = 1
            for j in range(2, k + 1):
                fact *= j
            term1 = mmul(mmul(P, power(mscale(-I, H))), P)
            term2 = mmul(power(mscale(-I, A)), P)
            return mscale(G(F(1, fact)), msub(term1, term2))
        check(is_zero(coeff(0)) and is_zero(coeff(1)), "D(t) has no t^0, t^1 term")
        check(coeff(2) == mscale(G(F(-1, 2)), mmul(B, Bd)),
              "t^2 coefficient = -(1/2) PHQHP")
        c3 = mscale(G(0, F(1, 6)),
                    madd(madd(mmul(mmul(A, B), Bd), mmul(mmul(B, Bd), A)),
                         mmul(mmul(B, C), Bd)))
        check(coeff(3) == c3, "t^3 coefficient = (i/6)(ABB^d+BB^dA+BCB^d)")
        # t^4: paths 1->...->1 of length 4 visiting block 2
        paths = [mmul(mmul(mmul(A, A), B), Bd), mmul(mmul(mmul(A, B), Bd), A),
                 mmul(mmul(mmul(B, Bd), A), A), mmul(mmul(mmul(A, B), C), Bd),
                 mmul(mmul(mmul(B, C), Bd), A), mmul(mmul(mmul(B, C), C), Bd),
                 mmul(mmul(mmul(B, Bd), B), Bd)]
        s4 = zeros(n)
        for t in paths:
            s4 = madd(s4, t)
        check(coeff(4) == mscale(G(F(1, 24)), s4), "t^4 coefficient block paths")


def _series_arg(t, terms):
    t = _exact_scalar(t, "series argument")
    if not (0 <= t <= 1):
        raise ValueError(f"alternating bounds stated for 0<=t<=1, got {t}")
    if isinstance(terms, bool) or not isinstance(terms, int) or terms < 2:
        raise ValueError(f"terms must be an int >= 2, got {terms!r}")
    return t


def cos_bounds(t, terms=12):
    """Rational alternating-series bounds for cos t, 0 <= t <= 1.
    Term magnitudes decrease (ratio t^2/((2k+1)(2k+2)) <= 1/2), so the
    last two partial sums bracket cos t; decreasing magnitudes are also
    checked exactly below."""
    t = _series_arg(t, terms)
    mags = [t ** (2 * k) / _fact(2 * k) for k in range(terms)]
    assert all(mags[k] >= mags[k + 1] for k in range(terms - 1))
    s = F(0)
    partials = []
    for k in range(terms):
        fact = 1
        for j in range(2, 2 * k + 1):
            fact *= j
        s += F((-1) ** k) * t ** (2 * k) / fact
        partials.append(s)
    lo = min(partials[-2], partials[-1])
    hi = max(partials[-2], partials[-1])
    return lo, hi


def _fact(n):
    r = 1
    for j in range(2, n + 1):
        r *= j
    return r


def sin_bounds(t, terms=12):
    """As cos_bounds; term ratio t^2/((2k+2)(2k+3)) <= 1/6 for t<=1;
    decreasing magnitudes checked exactly below."""
    t = _series_arg(t, terms)
    mags = [t ** (2 * k + 1) / _fact(2 * k + 1) for k in range(terms)]
    assert all(mags[k] >= mags[k + 1] for k in range(terms - 1))
    s = F(0)
    partials = []
    for k in range(terms):
        fact = 1
        for j in range(2, 2 * k + 2):
            fact *= j
        s += F((-1) ** k) * t ** (2 * k + 1) / fact
        partials.append(s)
    return min(partials[-2], partials[-1]), max(partials[-2], partials[-1])


def test_sharp_example():
    _set_kind("fixture")
    P = mat([[1, 0], [0, 0]])
    H = mat([[0, 1], [1, 0]])
    Q, A, B, Bd, C = blocks(P, H)
    check(is_zero(A) and is_zero(C), "X example: PHP = QHQ = 0")
    check(B == mat([[0, 1], [0, 0]]) and Bd == mat([[0, 0], [1, 0]]),
          "X example: PHQ = E12, QHP = E21, leakage ell = 1")
    check(mmul(B, Bd) == P, "X example: PHQHP = P")
    # D(t) = (cos t - 1) P, ||D(t)|| = 1 - cos t <= t^2/2 = ell^2 t^2/2,
    # with ratio -> 1: 1 - cos t >= t^2/2 - t^4/24.
    for t in [F(1, 2), F(1, 4), F(1, 10)]:
        lo, hi = cos_bounds(t)
        check(1 - hi >= t * t / 2 - t ** 4 / 24, "defect lower (series) bound")
        check(1 - lo <= t * t / 2, "defect upper <= t^2/2 (series lo bound, no slack)")
        check(1 - hi > 0, "defect positive for t>0 small")
        slo, shi = sin_bounds(t)
        # leakage probability sin^2 t <= t^2, >= (t - t^3/6)^2
        check(F(0) <= shi <= t and shi * shi <= t * t,
              "leakage prob <= ell^2 t^2 (series upper bound <= t, no slack)")
        check(slo >= t - t ** 3 / 6, "leakage amplitude lower bound")
    # Repeated projection: (cos(t/n))^n, t = 1, n >= 1.  Defect <= 1/(2n)
    # and >= u n/(1+u n) with u = 1/(2n^2) - 1/(24 n^4) (manuscript
    # LPC-4), so the 1/n rate and constant 1/2 are sharp as n -> infinity
    # (limit is analytic/written; these are exact finite-n bounds, no slack).
    for n in [1, 2, 3, 5, 10, 40]:
        lo, hi = cos_bounds(F(1, n))
        defect_lo = 1 - hi ** n
        defect_hi = 1 - lo ** n
        check(defect_hi <= F(1, 2 * n),
              f"repeated defect <= t^2/(2n), n={n}")
        u = F(1, 2 * n * n) - F(1, 24 * n ** 4)
        check(defect_lo >= n * u / (1 + n * u),
              f"repeated defect lower bound, n={n}")
    # t^3 remainder bound not attained on H = [[1,1],[1,0]] (this does
    # NOT prove the global optimal remainder constant is smaller; that
    # is open): c3 = (i/3) E11 exactly, while ell^2 h/2, h=(1+sqrt5)/2, > 4/5.
    H2 = mat([[1, 1], [1, 0]])
    _, A2, B2, Bd2, C2 = blocks(P, H2)
    c3 = mscale(G(0, F(1, 6)),
                madd(madd(mmul(mmul(A2, B2), Bd2), mmul(mmul(B2, Bd2), A2)),
                     mmul(mmul(B2, C2), Bd2)))
    check(c3 == mat([[G(0, F(1, 3)), 0], [0, 0]]), "c3 = (i/3) E11")
    # ell^2 = ||PHQ||_HS^2 computed, not assumed; the sqrt5 step is the
    # rational implication (11/5)^2 < 5 => sqrt5 > 11/5 (real sqrt is a
    # manuscript Term), giving ell^2*h/2 > 4/5 with h=(1+sqrt5)/2, while
    # |c3| = 1/3 computed from the matrix: remainder constant not sharp.
    check(hs2(B2) == 1 and c3[0][0].abs2() == F(1, 9)
          and F(11, 5) ** 2 < 5 and F(1, 3) < F(4, 5) == (1 + F(11, 5)) / 4,
          "ell=1, |c3|=1/3 < 4/5 < ell^2 h/2 (strict via (11/5)^2<5): t^3 constant not attained")


def test_norm_distinction():
    _set_kind("fixture")  # explicit norm witness
    # Operator vs HS vs trace, exact: P=diag(1,1,0,0), B=PHQ=diag(1,1/2)
    # embedded off-diagonal.  Singular values 1, 1/2: ell^2=1 (max),
    # ell_HS^2=tr(BB^d)=5/4 (sum), ||BB^d||_HS^2=17/16 < (ell*ell_HS)^2=5/4.
    # So HS upper bound ell*ell_HS*t^2/2 is not the leading term; trace
    # leading term is ell_HS^2*t^2/2, operator leading term ell^2*t^2/2.
    P = mat([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
    H = mat([[0, 0, 1, 0], [0, 0, 0, F(1, 2)],
             [1, 0, 0, 0], [0, F(1, 2), 0, 0]])
    Q, A, B, Bd, C = blocks(P, H)
    check(B == mat([[0, 0, 1, 0], [0, 0, 0, F(1, 2)],
                    [0, 0, 0, 0], [0, 0, 0, 0]]), "norm example B=diag(1,1/2) block")
    gram = mmul(B, Bd)
    check(gram == mat([[1, 0, 0, 0], [0, F(1, 4), 0, 0],
                       [0, 0, 0, 0], [0, 0, 0, 0]]), "Gram BB^d=diag(1,1/4,0,0)")
    check(mtrace(gram) == G(F(5, 4)) and hs2(Bd) == F(5, 4),
          "tr(Gram)=ell_HS^2=5/4 (sum of squared singular values)")
    check(hs2(gram) == F(17, 16) and hs2(gram) < F(5, 4),
          "||Gram||_HS^2=17/16 < (ell*ell_HS)^2=5/4: HS bound not leading term")
    check(max(gram[i][i].re for i in range(4)) == 1,
          "ell^2=1=max Gram eigenvalue (operator norm, diagonal witness)")


def test_tensor():
    _set_kind("property")  # seeded random H1,H2 instances
    rng = random.Random(7)
    H1, H2 = rand_hermitian(rng, 2), rand_hermitian(rng, 3)
    P1 = mat([[1, 0], [0, 0]])
    P2 = mat([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
    Q1, A1, B1, Bd1, C1 = blocks(P1, H1)
    Q2, A2, B2, Bd2, C2 = blocks(P2, H2)
    H = madd(kron(H1, eye(3)), kron(eye(2), H2))
    P = kron(P1, P2)
    Q, A, B, Bd, C = blocks(P, H)
    check(Bd == madd(kron(Bd1, P2), kron(P1, Bd2)),
          "tensor sum: QHP = Q1H1P1 (x) P2 + P1 (x) Q2H2P2")
    check(mmul(B, Bd) == madd(kron(mmul(B1, Bd1), P2), kron(P1, mmul(B2, Bd2))),
          "tensor sum: BB^d = B1B1^d (x) P2 + P1 (x) B2B2^d")
    rank1 = mtrace(P1).re
    rank2 = mtrace(P2).re
    check(hs2(Bd) == hs2(Bd1) * rank2 + rank1 * hs2(Bd2),
          "tensor sum: HS leakage adds with rank weights")
    # product-state leakage norm squared adds
    v1 = [G(1), G(0)]
    v2 = [G(F(3, 5)), G(F(4, 5)), G(0)]
    v = [v1[i] * v2[j] for i in range(2) for j in range(3)]
    check(vec_norm2(matvec(Bd, v))
          == vec_norm2(matvec(Bd1, v1)) + vec_norm2(matvec(Bd2, v2)),
          "product state: ||QHP v||^2 = sum of factor leakages")
    # P (x) I with product Hamiltonian H1 (x) H2
    Pp = kron(P1, eye(3))
    Hp = kron(H1, H2)
    _, _, Bp, Bdp, _ = blocks(Pp, Hp)
    check(Bdp == kron(Bd1, H2), "product H: QHP = (Q1H1P1) (x) H2")
    check(hs2(Bdp) == hs2(Bd1) * hs2(H2), "product H: HS leakage multiplies")


def test_tensor_operator_and_edge():
    _set_kind("fixture")  # explicit quadrature/edge witnesses
    # Operator quadrature exact witness: H_i=[[0,a_i],[a_i,0]], P_i=diag(1,0),
    # ell_i=|a_i|, ran P 1-dimensional, Gram entry = a_1^2+a_2^2 = ell^2.
    a1, a2 = F(3, 5), F(4, 5)
    P1 = mat([[1, 0], [0, 0]])
    H1 = mat([[0, a1], [a1, 0]])
    H2 = mat([[0, a2], [a2, 0]])
    H = madd(kron(H1, eye(2)), kron(eye(2), H2))
    P = kron(P1, P1)
    Q, A, B, Bd, C = blocks(P, H)
    gram = mmul(B, Bd)
    check(gram[0][0] == G(a1 * a1 + a2 * a2) and hs2(Bd) == a1 * a1 + a2 * a2,
          "tensor operator quadrature ell^2=ell_1^2+ell_2^2 (rank-1 witness)")
    # Edge: P_1=0 => P=0, ell=0 although ell_2>0.  Operator quadrature
    # formula needs P_1,P_2 nonzero; HS rank-weighted formula still holds.
    Z = zeros(2)
    Pz = kron(Z, P1)
    _, _, Bz, Bdz, _ = blocks(Pz, H)
    _, _, _, Bd2, _ = blocks(P1, H2)
    check(is_zero(Bdz) and hs2(Bd2) == a2 * a2 and hs2(Bdz) == 0,
          "tensor edge P_1=0: ell=0 != ell_2; quadrature needs P_i nonzero")


def test_descent_finite():
    # Sets: exhaustive over all 16 f (property), respects iff descends.
    _set_kind("property")
    X = range(4)
    q = {0: "a", 1: "a", 2: "b", 3: "b"}
    import itertools
    for vals in itertools.product(range(2), repeat=4):
        f = dict(zip(X, vals))
        respects = all(f[x] == f[y] for x in X for y in X if q[x] == q[y])
        descends = any(all(f[x] == g[q[x]] for x in X)
                       for g in (dict(zip("ab", gv))
                                 for gv in itertools.product(range(2), repeat=2)))
        check(respects == descends, "set descent iff fibre-respecting")
    _set_kind("fixture")
    # Joint report strictly stronger than either report alone (computed,
    # not deferred to Lean): X = Bool^2, q1/q2 the coordinates,
    # f = xor. f factors through (q1,q2) but through neither alone:
    # brute-force every candidate decoder for each report.
    pts = [(a, b) for a in (0, 1) for b in (0, 1)]
    f = {pt: pt[0] ^ pt[1] for pt in pts}
    def factors(report):
        keys = sorted({report(pt) for pt in pts})
        return any(all(f[pt] == g[report(pt)] for pt in pts)
                   for g in (dict(zip(keys, gv)) for gv in
                             itertools.product(range(2), repeat=len(keys))))
    check(factors(lambda pt: pt) and not factors(lambda pt: pt[0])
          and not factors(lambda pt: pt[1]),
          "joint report descends, neither coordinate report alone does")
    # Dynamics strictly weaker than fibre-respecting is computed in
    # test_descent_counterexamples (quotient dynamics witness).
    # Joint strictly weaker: snd descends through (fst,snd), not fst.
    pairs = [(a, b) for a in (0, 1) for b in (0, 1)]
    check(any(all(p[1] == g[p] for p in pairs)
              for g in [dict(zip(pairs, vals))
                        for vals in __import__("itertools").product((0, 1), repeat=4)]),
          "snd descends through joint report (fst,snd)")
    check(not any(all(p[1] == g[p[0]] for p in pairs)
                  for g in [dict(zip((0, 1), vals))
                            for vals in __import__("itertools").product((0, 1), repeat=2)]),
          "snd does not descend through fst alone")
    # Dynamics weaker: T flips second coordinate, q=fst: q o T=q descends,
    # T does not respect q-fibres.
    T = {(a, b): (a, 1 - b) for a in (0, 1) for b in (0, 1)}
    check(all(T[p][0] == p[0] for p in pairs)
          and T[(0, 0)] != T[(0, 1)],
          "quotient dynamics descends, T not fibre-respecting")
    # Greedy vs shortest separating family: reports cover pairs {1..6}.
    reports = {"A": {1, 2, 3, 4}, "B": {1, 2, 5}, "C": {3, 4, 6}}
    universe = {1, 2, 3, 4, 5, 6}
    uncovered, greedy = set(universe), []
    while uncovered:
        best = max(reports, key=lambda r: len(reports[r] & uncovered))
        greedy.append(best)
        uncovered -= reports[best]
    optimum = min(k for k in range(4)
                  for combo in combinations(reports, k)
                  if set().union(*(reports[r] for r in combo)) == universe)
    check(greedy == ["A", "B", "C"] and optimum == 2
          and reports["B"] | reports["C"] == universe,
          "greedy separating family (3) is not shortest (2)")


def test_descent_counterexamples():
    _set_kind("fixture")
    # Linear: q(x,y)=x (row [1,0]). f(x,y)=y (row [0,1]) does not descend:
    # ker q is spanned by (0,1), on which f is 1 != 0 (basis computation,
    # not sample points). f(x,y)=2x descends: its row is 2 * q's row.
    qrow, fy, f2x = (F(1), F(0)), (F(0), F(1)), (F(2), F(0))
    ker_vec = (F(0), F(1))
    dot = lambda r, v: r[0] * v[0] + r[1] * v[1]
    check(dot(qrow, ker_vec) == 0 and dot(fy, ker_vec) == 1,
          "ker q not subset ker f for f(x,y)=y: no descent")
    check(f2x == tuple(2 * c for c in qrow), "f(x,y)=2x = 2*q descends")
    # Algebra: A = Q^2 pointwise, q = id, f(a,b) = (a+b, 0): linear
    # (checked on basis pairs + scalars) but not multiplicative, so the
    # descended map (g = f, q = id) is not an algebra map. Set/linear
    # descent does not imply algebra descent.
    def fmul(v, w):
        return (v[0] * w[0], v[1] * w[1])
    def f(v):
        return (v[0] + v[1], F(0))
    basis = [(F(1), F(0)), (F(0), F(1))]
    check(all(f((a[0] + b[0], a[1] + b[1]))
              == (f(a)[0] + f(b)[0], f(a)[1] + f(b)[1])
              for a in basis for b in basis)
          and all(f((c * a[0], c * a[1])) == (c * f(a)[0], c * f(a)[1])
                  for a in basis for c in (F(2), F(-1, 3))),
          "f linear on basis/scalars")
    check(f(fmul(basis[0], basis[1]))
          != fmul(f(basis[0]), f(basis[1])),
          "linear non-multiplicative f descends (q=id) to non-algebra map")
    # Graded: degrees are data, mismatch computed from them. X={a} deg 0,
    # Y={y} deg 1, Z={z} deg 0; q(a)=y, f(a)=z homogeneous of degree 0,
    # forced g(y)=z has degree degZ-degY = -1 != 0: not homogeneous.
    deg = {"a": 0, "y": 1, "z": 0}
    check(deg["z"] - deg["a"] == 0 and deg["z"] - deg["y"] != 0,
          "degree-mixing q: descended map not homogeneous")
    # Partial dynamics, both failure modes by exhausting every candidate
    # beta (nonexistence here is proved by the finite enumeration, not
    # by a normalizer failing to find one).
    # (i) domain not saturated: q const a, alpha(0)=0, alpha(1)=undefined.
    # A descended beta(a) would need to be both defined (from 0) and
    # undefined (from 1): no beta in {0,1,None} works.
    alpha = {0: 0, 1: None}
    def beta_works_i(beta):
        return all((alpha[x] is None) == (beta is None)
                   and (alpha[x] is None or beta == 0) for x in (0, 1))
    check(not any(beta_works_i(b) for b in (0, 1, None)),
          "partial: domain not saturated, no descended beta exists")
    # (ii) domain saturated, values do not respect fibres:
    # q: 0,1->a; 2->b; 3->c; alpha(0)=2, alpha(1)=3. Every beta(a) in
    # {b,c} contradicts one of the two values.
    qq = {0: "a", 1: "a", 2: "b", 3: "c"}
    alpha2 = {0: 2, 1: 3, 2: 2, 3: 3}
    check(not any(all(beta == qq[alpha2[x]] for x in (0, 1))
                  for beta in ("b", "c")),
          "partial: saturated domain, no descended beta exists")
    # Dynamics weaker: T swaps fibre, q o T descends (fibre-constant on
    # all pairs, computed), T itself does not respect fibres.
    # Graded: q mixes degree; homogeneous preimage fails.
    # X = {a}, degX a = 0; Y = {y}, degY y = 1; f(a) = z, degZ z = 0.
    # f homogeneous degree 0 and respects fibres, g(y)=z has degree 0 != 1+0.
    degX, degY, degZ = {"a": 0}, {"y": 1}, {"z": 0}
    qq2, ff = {"a": "y"}, {"a": "z"}
    g_desc = {qq2[x]: ff[x] for x in qq2}
    check(degZ[ff["a"]] == degX["a"] + 0
          and degZ[g_desc["y"]] != degY["y"] + 0,
          "degree-mixing q: f homogeneous deg 0, descended g not homogeneous")
    # Partial dynamics: domain not saturated.
    # X={0,1}, q const, alpha(0)=0, alpha(1)=undefined: no beta.
    alpha = {0: 0, 1: None}
    # q constant to "a": beta("a") in {"a", None}; neither matches both.
    check(not any(all((None if alpha[x] is None else "a") == beta
                      for x in (0, 1)) for beta in ("a", None)),
          "partial: domain not saturated, no descended beta (brute force)")
    # Partial dynamics: domain saturated, values do not respect.
    # X={0,1,2,3}, q: 0,1->a; 2->b; 3->c; alpha(0)=2, alpha(1)=3.
    qq = {0: "a", 1: "a", 2: "b", 3: "c"}
    alpha2 = {0: 2, 1: 3, 2: 2, 3: 3}
    check(qq[0] == qq[1] and qq[alpha2[0]] != qq[alpha2[1]]
          and not any(all(qq[alpha2[x]] == beta[qq[x]] for x in alpha2)
                      for beta in [dict(zip("abc", vals)) for vals in
                                   __import__("itertools").product("abc", repeat=3)]),
          "partial: saturated domain, values do not respect, no beta (brute force)")
    # Dynamics weaker: T swaps fibre, q o T descends, T does not respect.
    T = {0: 1, 1: 0, 2: 2}
    q3 = {0: "a", 1: "a", 2: "b"}
    check(T[0] != T[1]
          and all(q3[T[x]] == q3[T[y]] for x in T for y in T if q3[x] == q3[y]),
          "quotient dynamics strictly weaker than fibre-respecting")


def test_controls():
    _set_kind("control")
    P = mat([[1, 0], [0, 0]])
    Q = mat([[0, 0], [0, 1]])
    # Non-self-adjoint H = E12: QHP = 0 but PHQ != 0, [P,H] != 0.
    H = mat([[0, 1], [0, 0]])
    check(is_zero(mmul(mmul(Q, H), P)), "control: QHP=0 for H=E12")
    check(not is_zero(mmul(mmul(P, H), Q)), "control: PHQ != 0 for H=E12")
    check(msub(mmul(P, H), mmul(H, P)) == H, "control: [P,H]=E12 != 0")
    # Commutator identity holds for ANY P (Q := I-P), even non-idempotent.
    rng = random.Random(3)
    for _ in range(10):
        Pp = mat([[G(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(3)]
                  for _ in range(3)])
        Hh = rand_hermitian(rng, 3)
        Qq = msub(eye(3), Pp)
        check(msub(mmul(Pp, Hh), mmul(Hh, Pp))
              == msub(mmul(mmul(Pp, Hh), Qq), mmul(mmul(Qq, Hh), Pp)),
              "[P,H]=PHQ-QHP for arbitrary P")
    # Oblique idempotent P=[[1,1],[0,0]], H=E12: QHP=0, PHQ != 0.
    Po = mat([[1, 1], [0, 0]])
    Qo = msub(eye(2), Po)
    check(mmul(Po, Po) == Po and dagger(Po) != Po, "oblique idempotent")
    check(is_zero(mmul(mmul(Qo, H), Po)), "oblique: QHP=0")
    check(not is_zero(mmul(mmul(Po, H), Qo)), "oblique: PHQ != 0")
    # Self-adjoint H but P not idempotent: P=2 diag(1,0), H=X.
    P2 = mat([[2, 0], [0, 0]])
    Q2 = msub(eye(2), P2)
    Hx = mat([[0, 1], [1, 0]])
    check(mmul(P2, P2) != P2, "control: P not idempotent")
    check(not is_zero(mmul(mmul(P2, Hx), Q2)), "control: PHQ != 0 (non-idempotent)")
    # Malformed / dimensional / contamination controls: each must raise,
    # never silently truncate, coerce a float, or count as a pass.
    expect_raises((ValueError, TypeError), lambda: mat([[1, 2], [3]]),
                  "control: ragged matrix rejected")
    expect_raises((ValueError, TypeError), lambda: mat([]),
                  "control: empty matrix rejected")
    expect_raises((ValueError, TypeError), lambda: mat([[1.0]]),
                  "control: float entry rejected (no float contamination)")
    expect_raises((ValueError, TypeError), lambda: G(True),
                  "control: bool entry rejected")
    expect_raises(ValueError, lambda: madd(eye(2), eye(3)),
                  "control: madd dimension mismatch rejected")
    expect_raises(ValueError, lambda: mmul(eye(2), eye(3)),
                  "control: mmul dimension mismatch rejected")
    expect_raises(ValueError, lambda: matvec(eye(2), [G(1)]),
                  "control: matvec length mismatch rejected")
    expect_raises(ValueError, lambda: mtrace(mat([[1, 2, 3], [4, 5, 6]])),
                  "control: mtrace non-square rejected")
    expect_raises(ValueError, lambda: zeros(2, 0),
                  "control: zeros(2,0) rejected, not read as zeros(2)")
    expect_raises(ValueError, lambda: eye(0),
                  "control: eye(0) rejected")
    expect_raises((ValueError, TypeError), lambda: cos_bounds(F(2)),
                  "control: cos_bounds outside [0,1] rejected")
    expect_raises((ValueError, TypeError), lambda: sin_bounds(0.5),
                  "control: sin_bounds float argument rejected")
    expect_raises(TypeError, lambda: check(1, "non-bool condition"),
                  "control: truthy non-bool check condition rejected")
    expect_raises(ValueError,
                  lambda: check(bool(1), "lean result", kind="external"),
                  "control: external result cannot register as Python check")
    # Fraction repr: exact, no '+'-format crash, round-trips.
    gval = G(F(1, 2), F(-3, 4))
    check(repr(gval) == "G(Fraction(1, 2), Fraction(-3, 4))"
          and eval(repr(gval), {"G": G, "Fraction": F}) == gval
          and str(gval) == "(1/2-3/4i)",
          "control: G repr exact and round-trippable")


_TESTS = (test_block_identities, test_sharp_example, test_norm_distinction,
          test_tensor, test_tensor_operator_and_edge, test_descent_finite,
          test_descent_counterexamples, test_controls)


def run_all():
    """Run every test; return counts by kind. Fail closed: a test that
    did not run to completion, an empty kind, or a nonzero external
    count is an error, not a pass with a smaller total."""
    for k in COUNTS:
        COUNTS[k] = 0
    completed = []
    for fn in _TESTS:
        fn()
        completed.append(fn.__name__)
    if completed != [fn.__name__ for fn in _TESTS]:
        raise AssertionError(f"incomplete run: {completed}")
    if COUNTS["external"] != 0:
        raise AssertionError("external results counted as Python checks")
    for kind in ("property", "fixture", "control"):
        if COUNTS[kind] == 0:
            raise AssertionError(f"no {kind} checks executed")
    return dict(COUNTS)


if __name__ == "__main__":
    try:
        counts = run_all()
    except Exception as e:
        print(f"linear_projection_core: FAILED: {type(e).__name__}: {e}",
              file=sys.stderr)
        sys.exit(1)
    total = sum(counts.values())
    print(f"linear_projection_core: {total} exact checks passed "
          f"(property={counts['property']}, fixture={counts['fixture']}, "
          f"control={counts['control']}, external={counts['external']})")
    sys.exit(0)

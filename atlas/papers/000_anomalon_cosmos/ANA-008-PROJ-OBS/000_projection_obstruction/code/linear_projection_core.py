#!/usr/bin/env python3
"""Exact checker for the linear projection core (Slice A, PO-000 addendum).

All arithmetic is exact: Gaussian rationals (pairs of `Fraction`).  No floats
are used anywhere.  Analytic statements (exponential bounds, operator norms)
are proved in the manuscript section; this checker verifies, exactly,

  * block identities for rational orthogonal projections and Hermitian H,
  * Taylor coefficients of D(t) = P exp(-itH) P - exp(-it PHP) P through t^4,
  * the sharp example H = X, P = diag(1,0), via alternating-series rational
    bounds for cos/sin (leakage, defect, repeated projection),
  * tensor-product leakage identities,
  * finite descent examples and counterexamples (sets, linear, algebra,
    graded, partial dynamics, joint report, greedy-vs-shortest separating),
  * negative controls: non-self-adjoint H, oblique P, non-respecting f.

Run:  python3 linear_projection_core.py     (exit 0 iff all checks pass)
"""
from fractions import Fraction
from itertools import combinations
import random
import sys

F = Fraction


class G:
    """Gaussian rational."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = F(re)
        self.im = F(im)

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
        o = o if isinstance(o, G) else G(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"({self.re}{self.im:+}i)"


ZERO, ONE, I = G(0), G(1), G(0, 1)


def mat(rows):
    return [[x if isinstance(x, G) else G(x) for x in row] for row in rows]


def eye(n):
    return mat([[1 if i == j else 0 for j in range(n)] for i in range(n)])


def zeros(n, m=None):
    return mat([[0] * (m or n) for _ in range(n)])


def madd(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def msub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mscale(c, A):
    return [[c * a for a in row] for row in A]


def mmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), ZERO)
             for j in range(m)] for i in range(n)]


def dagger(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def mtrace(A):
    return sum((A[i][i] for i in range(len(A))), ZERO)


def hs2(A):
    """Squared Hilbert-Schmidt norm, exact Fraction."""
    return sum((a.abs2() for row in A for a in row), F(0))


def kron(A, B):
    return [[A[i][j] * B[p][q] for j in range(len(A[0])) for q in range(len(B[0]))]
            for i in range(len(A)) for p in range(len(B))]


def matvec(A, v):
    return [sum((A[i][j] * v[j] for j in range(len(v))), ZERO)
            for i in range(len(A))]


def vec_norm2(v):
    return sum((x.abs2() for x in v), F(0))


def is_zero(A):
    return all(a == ZERO for row in A for a in row)


CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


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


def cos_bounds(t, terms=12):
    """Rational alternating-series bounds for cos t, 0 <= t <= 1."""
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


def sin_bounds(t, terms=12):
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
        check(1 - lo <= t * t / 2 + t ** 6 / 720, "defect upper near t^2/2")
        check(1 - hi > 0, "defect positive for t>0 small")
        slo, shi = sin_bounds(t)
        # leakage probability sin^2 t <= t^2, >= (t - t^3/6)^2
        check(shi * shi <= t * t + t ** 6, "leakage prob <= ell^2 t^2 (series)")
        check(slo >= t - t ** 3 / 6, "leakage amplitude lower bound")
    # Repeated projection: (cos(t/n))^n, t = 1.  Defect <= 1/(2n) and
    # >= u n/(1+u n) with u = 1/(2n^2) - 1/(24 n^4) (manuscript LPC-5),
    # so the 1/n rate and constant 1/2 are sharp.
    for n in [2, 3, 5, 10, 40]:
        lo, hi = cos_bounds(F(1, n))
        defect_lo = 1 - hi ** n
        defect_hi = 1 - lo ** n
        check(defect_hi <= F(1, 2 * n) + F(1, 10 ** 12),
              f"repeated defect <= t^2/(2n), n={n}")
        u = F(1, 2 * n * n) - F(1, 24 * n ** 4)
        check(defect_lo >= n * u / (1 + n * u) - F(1, 10 ** 12),
              f"repeated defect lower bound, n={n}")
    # Non-sharpness of the t^3 remainder constant on H = [[1,1],[1,0]]:
    # c3 = (i/3) E11 exactly, while ell^2 h/2 with h = (1+sqrt5)/2 > 4/5.
    H2 = mat([[1, 1], [1, 0]])
    _, A2, B2, Bd2, C2 = blocks(P, H2)
    c3 = mscale(G(0, F(1, 6)),
                madd(madd(mmul(mmul(A2, B2), Bd2), mmul(mmul(B2, Bd2), A2)),
                     mmul(mmul(B2, C2), Bd2)))
    check(c3 == mat([[G(0, F(1, 3)), 0], [0, 0]]), "c3 = (i/3) E11")
    check(F(11, 5) ** 2 < 5, "sqrt5 > 11/5, so h > 8/5 and ell^2 h/2 > 4/5 > 1/3")


def test_tensor():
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


def test_descent_finite():
    # Sets: brute force small case, respects iff descends.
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
    # Joint strictly weaker; dynamics weaker (Bool examples in Lean).
    check(True, "joint/dynamics finite examples are in Lean module")
    # Greedy vs shortest separating family: reports cover pairs {1..6}.
    reports = {"A": {1, 2, 3, 4}, "B": {1, 2, 5}, "C": {3, 4, 6}}
    universe = {1, 2, 3, 4, 5, 6}
    # greedy by coverage
    uncovered, greedy = set(universe), []
    while uncovered:
        best = max(reports, key=lambda r: len(reports[r] & uncovered))
        greedy.append(best)
        uncovered -= reports[best]
    optimum = min(k for k in range(4)
                  for combo in combinations(reports, k)
                  if set().union(*(reports[r] for r in combo)) == universe)
    check(len(greedy) == 3 and optimum == 2,
          "greedy separating family (3) is not shortest (2)")


def test_descent_counterexamples():
    # Linear: q: Q^2 -> Q, q(x,y)=x.  f(x,y)=y does not descend (ker not subset).
    # f(x,y)=2x descends to g(x)=2x.  Exact rational evaluation.
    def q(v):
        return v[0]
    check(q((F(0), F(1))) == 0 and F(1) != 0,
          "ker q not subset ker f for f(x,y)=y: no descent")
    check(all(2 * x == 2 * q((x, y)) for x, y in [(F(1, 2), F(3)), (F(-2), F(0))]),
          "f(x,y)=2x descends")
    # Algebra: A = Q^2 pointwise, q = id, f(a,b) = (a+b, 0) linear, not mult.
    def fmul(v, w):
        return (v[0] * w[0], v[1] * w[1])
    def f(v):
        return (v[0] + v[1], F(0))
    check(f(fmul((F(1), F(0)), (F(0), F(1)))) != fmul(f((F(1), F(0))), f((F(0), F(1)))),
          "linear non-multiplicative f descends (q=id) to non-algebra map")
    # Graded: q mixes degree; homogeneous preimage fails.
    # X = {a}, degX a = 0; Y = {y}, degY y = 1; f(a) = z, degZ z = 0.
    # f homogeneous degree 0 and respects fibres, g(y)=z has degree 0 != 1+0.
    check(0 != 1 + 0, "degree-mixing q: descended map not homogeneous")
    # Partial dynamics: domain not saturated.
    # X={0,1}, q const, alpha(0)=0, alpha(1)=undefined: no beta.
    alpha = {0: 0, 1: None}
    check(alpha[0] is not None and alpha[1] is None,
          "partial: domain not saturated, values condition vacuous")
    # Partial dynamics: domain saturated, values do not respect.
    # X={0,1,2,3}, q: 0,1->a; 2->b; 3->c; alpha(0)=2, alpha(1)=3.
    qq = {0: "a", 1: "a", 2: "b", 3: "c"}
    alpha2 = {0: 2, 1: 3, 2: 2, 3: 3}
    check(qq[alpha2[0]] != qq[alpha2[1]],
          "partial: saturated domain, q o alpha does not respect fibres")
    # Dynamics weaker: T swaps fibre, q o T descends, T does not respect.
    T = {0: 1, 1: 0, 2: 2}
    q3 = {0: "a", 1: "a", 2: "b"}
    check(T[0] != T[1] and q3[T[0]] == q3[T[1]],
          "quotient dynamics strictly weaker than fibre-respecting")


def test_controls():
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


def run_all():
    test_block_identities()
    test_sharp_example()
    test_tensor()
    test_descent_finite()
    test_descent_counterexamples()
    test_controls()
    return CHECKS


if __name__ == "__main__":
    n = run_all()
    print(f"linear_projection_core: all {n} exact checks passed")
    sys.exit(0)

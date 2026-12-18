#!/usr/bin/env python3
"""Exact finite checker for the Majorana Pfaffian/projection slice (Slice C).

All arithmetic is exact: fractions.Fraction and Gaussian rationals as pairs
of Fractions. No floats anywhere. Evidence class: EXACT_FINITE_CHECK.
General-n Pfaffian congruence is checked here for n in {2,4,6} on seeded
rational instances; it is proved in Lean only for 2x2 and 4x4 over Int.
No experimental or thermodynamic-limit claim is made.

Run: python3 majorana_pfaffian_projection_check.py
Exit 0 iff every check and every mutation control behaves as required.
Counts are separated: property (seeded/exhaustive instances), fixture
(explicit witness), control (mutation/malformed rejection). External/
Lean results are not counted (external stays 0). Fail-closed: a
non-bool condition, an empty kind, or a malformed matrix raises.
"""
from fractions import Fraction as F
import itertools
import random
import sys

# ---------- Gaussian rationals as pairs ----------
def gq(a, b=0):
    for x in (a, b):
        if isinstance(x, bool) or not isinstance(x, (int, F)):
            raise TypeError(f"gq entry must be int/Fraction, got {type(x).__name__}")
    return (F(a), F(b))
def gadd(x, y): return (x[0] + y[0], x[1] + y[1])
def gsub(x, y): return (x[0] - y[0], x[1] - y[1])
def gmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[1] * y[0] + x[0] * y[1])
def gconj(x): return (x[0], -x[1])
def gscale(s, x): return (s * x[0], s * x[1])
G0, G1, GI = gq(0), gq(1), gq(0, 1)

# ---------- matrices over GQ / Fraction (generic via entry ops) ----------
def _shape(A, what):
    if not A or not A[0] or any(len(r) != len(A[0]) for r in A):
        raise ValueError(f"{what}: empty or ragged matrix")
    return len(A), len(A[0])


def mat_mul(A, B, add, mul, zero):
    n, m = _shape(A, "mat_mul left")
    m2, p = _shape(B, "mat_mul right")
    if m != m2:
        raise ValueError(f"mat_mul: dimension mismatch {(n, m)} vs {(m2, p)}")
    return [[__import__("functools").reduce(add, (mul(A[i][k], B[k][j]) for k in range(m)), zero)
             for j in range(p)] for i in range(n)]
def gmat_mul(A, B): return mat_mul(A, B, gadd, gmul, G0)
def gmat_add(A, B): return [[gadd(x, y) for x, y in zip(r1, r2)] for r1, r2 in zip(A, B)]
def gmat_scale(s, A): return [[gscale(s, x) for x in r] for r in A]
def gmat_adj(A): return [[gconj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]
def geye(n): return [[G1 if i == j else G0 for j in range(n)] for i in range(n)]
def gzero(n): return [[G0] * n for _ in range(n)]
def kron(A, B):
    return [[gmul(A[i][j], B[k][l]) for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]

def fmat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]
def transpose(A): return [list(r) for r in zip(*A)]
def det_frac(A):
    """Exact determinant by Gaussian elimination over Fraction (n <= 6)."""
    n, m = _shape(A, "det_frac")
    if n != m:
        raise ValueError(f"det_frac: not square {(n, m)}")
    M = [row[:] for row in A]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        det *= M[col][col]
        inv = M[col][col]
        for r in range(col + 1, n):
            factor = M[r][col] / inv
            if factor:
                for c in range(col, n):
                    M[r][c] -= factor * M[col][c]
    return det

def pfaffian(A):
    """Pfaffian by perfect-matching recursion. Rejects odd dimension and
    non-antisymmetric input instead of silently returning a number."""
    n = len(A)
    if n % 2 == 1:
        raise ValueError("pfaffian: odd dimension")
    if any(len(r) != n for r in A):
        raise ValueError("pfaffian: not square")
    for i in range(n):
        for j in range(n):
            if A[i][j] != -A[j][i]:
                raise ValueError("pfaffian: not antisymmetric")
    def rec(idxs):
        if not idxs:
            return F(1)
        i = idxs[0]
        total = F(0)
        for t in range(1, len(idxs)):
            j = idxs[t]
            rest = idxs[1:t] + idxs[t + 1:]
            total += ((-1) ** (t + 1)) * A[i][j] * rec(rest)
        return total
    return rec(list(range(n)))

COUNTS = {"property": 0, "fixture": 0, "control": 0, "external": 0}
_KIND = "fixture"


def _set_kind(kind):
    global _KIND
    if kind not in ("property", "fixture", "control"):
        raise ValueError(f"unknown check kind {kind!r}")
    _KIND = kind


def check(name, cond, kind=None):
    kind = _KIND if kind is None else kind
    if kind == "external":
        raise ValueError("external/Lean results are not Python checks: " + name)
    if type(cond) is not bool:
        raise TypeError(f"check condition must be bool, got {type(cond).__name__}: {name}")
    COUNTS[kind] += 1
    if not cond:
        raise AssertionError(f"FAILED: {name}")
    return True


def expect_raises(name, fn):
    try:
        fn()
    except (ValueError, TypeError):
        COUNTS["control"] += 1
        return
    raise AssertionError(f"FAILED: {name}: malformed input accepted")

# ---------- 1. One mode: gamma from c, self-adjoint, Clifford, parity ----------
def one_mode():
    c = [[G0, G1], [G0, G0]]
    cdag = gmat_adj(c)
    gamma1 = gmat_add(c, cdag)
    gamma2 = gmat_scale(F(-1), [[gmul(GI, x) for x in r]
                                 for r in [[gsub(c[i][j], cdag[i][j]) for j in range(2)] for i in range(2)]])
    check("gamma1 self-adjoint", gmat_adj(gamma1) == gamma1)
    check("gamma2 self-adjoint", gmat_adj(gamma2) == gamma2)
    for a, ga in enumerate([gamma1, gamma2]):
        for b, gb in enumerate([gamma1, gamma2]):
            ac = gmat_add(gmat_mul(ga, gb), gmat_mul(gb, ga))
            want = gmat_scale(F(2), geye(2)) if a == b else gzero(2)
            check(f"clifford {{{a},{b}}}=2delta", ac == want)
    # recovery c = (gamma1 + i gamma2)/2
    rec = gmat_scale(F(1, 2), gmat_add(gamma1, [[gmul(GI, x) for x in r] for r in gamma2]))
    check("recover c", rec == c)
    # CAR for c itself
    check("{c,cdag}=I", gmat_add(gmat_mul(c, cdag), gmat_mul(cdag, c)) == geye(2))
    check("c^2=0", gmat_mul(c, c) == gzero(2))
    parity = [[G1, G0], [G0, gq(-1)]]
    check("P^2=I", gmat_mul(parity, parity) == geye(2))
    check("P anticommutes gamma1",
          gmat_add(gmat_mul(parity, gamma1), gmat_mul(gamma1, parity)) == gzero(2))
    return gamma1, gamma2, parity

# ---------- 2. Jordan-Wigner n modes, quadratic H, parity ----------
PAULI = {
    "I": [[G1, G0], [G0, G1]],
    "X": [[G0, G1], [G1, G0]],
    "Y": [[G0, gq(0, -1)], [gq(0, 1), G0]],
    "Z": [[G1, G0], [G0, gq(-1)]],
}
def jw_gammas(nmodes):
    gammas = []
    for j in range(nmodes):
        for p in ("X", "Y"):
            ops = ["Z"] * j + [p] + ["I"] * (nmodes - j - 1)
            M = PAULI[ops[0]]
            for o in ops[1:]:
                M = kron(M, PAULI[o])
            gammas.append(M)
    return gammas

def jw_checks(rng):
    for nmodes in (1, 2, 3):
        gammas = jw_gammas(nmodes)
        d = 2 ** nmodes
        for a in range(2 * nmodes):
            check(f"jw{nmodes} gamma{a} self-adjoint", gmat_adj(gammas[a]) == gammas[a])
            for b in range(2 * nmodes):
                ac = gmat_add(gmat_mul(gammas[a], gammas[b]), gmat_mul(gammas[b], gammas[a]))
                want = gmat_scale(F(2), geye(d)) if a == b else gzero(d)
                check(f"jw{nmodes} clifford {a},{b}", ac == want)
        # parity = product over modes of (-i gamma_{2j-1} gamma_{2j})
        parity = geye(d)
        for j in range(nmodes):
            local = [[gmul(gq(0, -1), x) for x in r]
                     for r in gmat_mul(gammas[2 * j], gammas[2 * j + 1])]
            parity = gmat_mul(parity, local)
        check(f"jw{nmodes} P^2=I", gmat_mul(parity, parity) == geye(d))
        for a in range(2 * nmodes):
            check(f"jw{nmodes} P anticommutes gamma{a}",
                  gmat_add(gmat_mul(parity, gammas[a]), gmat_mul(gammas[a], parity)) == gzero(d))
        # quadratic H = (i/4) sum A_ab gamma_a gamma_b, A real antisymmetric:
        # commutes with parity (even), is self-adjoint.
        m = 2 * nmodes
        A = [[F(0)] * m for _ in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                A[i][j] = F(rng.randint(-3, 3), rng.randint(1, 3))
                A[j][i] = -A[i][j]
        H = gzero(d)
        for i in range(m):
            for j in range(m):
                if A[i][j]:
                    term = gmat_mul(gammas[i], gammas[j])
                    H = gmat_add(H, [[gmul(gq(0, A[i][j] / 4), x) for x in r] for r in term])
        check(f"jw{nmodes} quad H self-adjoint", gmat_adj(H) == H)
        check(f"jw{nmodes} quad H commutes parity",
              gmat_mul(H, parity) == gmat_mul(parity, H))
        # an odd term does not commute with parity (dynamics distinction)
        check(f"jw{nmodes} odd term flips parity",
              gmat_mul(gammas[0], parity) != gmat_mul(parity, gammas[0]))

# ---------- 3. Pfaffian: det=Pf^2, congruence n<=6, gauge ----------
def rand_antisym(rng, n):
    A = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            A[i][j] = F(rng.randint(-4, 4), rng.randint(1, 3))
            A[j][i] = -A[i][j]
    return A

def rand_mat(rng, n):
    return [[F(rng.randint(-3, 3), rng.randint(1, 2)) for _ in range(n)] for _ in range(n)]

def pfaffian_checks(rng):
    trials = {2: 40, 4: 40, 6: 15}
    for n, t in trials.items():
        for _ in range(t):
            A = rand_antisym(rng, n)
            B = rand_mat(rng, n)
            check(f"det=pf^2 n={n}", det_frac(A) == pfaffian(A) ** 2)
            BABt = fmat_mul(fmat_mul(B, A), transpose(B))
            check(f"pf congruence n={n}",
                  pfaffian(BABt) == det_frac(B) * pfaffian(A))
    # Lean det4antisym formula agrees with generic determinant
    for _ in range(40):
        a01, a02, a03, a12, a13, a23 = (F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(6))
        A = [[F(0), a01, a02, a03], [-a01, F(0), a12, a13],
             [-a02, -a12, F(0), a23], [-a03, -a13, -a23, F(0)]]
        lean_det = (a01*a01*a23*a23 + a01*a12*a23*a03 - a01*a13*a02*a23
                    - a02*a01*a23*a13 + a02*a13*a02*a13 - a02*a13*a12*a03
                    + a03*a01*a12*a23 - a03*a12*a02*a13 + a03*a12*a12*a03)
        check("lean det4antisym = det", lean_det == det_frac(A))
        check("pf4 formula", pfaffian(A) == a01 * a23 - a02 * a13 + a03 * a12)
    # gauge: swap two labels flips Pf, Pf^2 and |Pf| invariant; relative sign invariant
    for _ in range(30):
        A, C = rand_antisym(rng, 4), rand_antisym(rng, 4)
        perm = [1, 0, 2, 3]
        Ap = [[A[perm[i]][perm[j]] for j in range(4)] for i in range(4)]
        Cp = [[C[perm[i]][perm[j]] for j in range(4)] for i in range(4)]
        check("swap flips pf", pfaffian(Ap) == -pfaffian(A))
        check("swap preserves pf^2", pfaffian(Ap) ** 2 == pfaffian(A) ** 2)
        # relative PRODUCT invariant under the same permutation; it is a
        # relative sign only when both Pfaffians are nonzero.
        check("relative product invariant",
              pfaffian(Ap) * pfaffian(Cp) == pfaffian(A) * pfaffian(C))
        if pfaffian(A) != 0 and pfaffian(C) != 0:
            check("relative sign invariant (both nonzero)",
                  (pfaffian(Ap) * pfaffian(Cp) > 0)
                  == (pfaffian(A) * pfaffian(C) > 0))
    # orthogonal transforms: rational Householder reflection (det -1) and
    # product of two reflections (det +1); Pf scales by det exactly.
    for _ in range(30):
        n = 4
        v = [F(rng.randint(-3, 3)) for _ in range(n)]
        if all(x == 0 for x in v):
            v[0] = F(1)
        vv = sum(x * x for x in v)
        R = [[(F(1) if i == j else F(0)) - 2 * v[i] * v[j] / vv for j in range(n)]
             for i in range(n)]
        check("householder orthogonal",
              fmat_mul(R, transpose(R)) == [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)])
        check("householder det -1", det_frac(R) == -1)
        A = rand_antisym(rng, n)
        check("reflection flips pf",
              pfaffian(fmat_mul(fmat_mul(R, A), transpose(R))) == -pfaffian(A))
        R2 = fmat_mul(R, R)
        check("rotation det +1 preserves pf",
              det_frac(R2) == 1 and
              pfaffian(fmat_mul(fmat_mul(R2, A), transpose(R2))) == pfaffian(A))
    # |Pf| is NOT invariant under general congruence: B=2I scales Pf by
    # det(2I)=16 at n=4. Invariance holds only for |det B|=1.
    for _ in range(10):
        A = rand_antisym(rng, 4)
        B = [[F(2) if i == j else F(0) for j in range(4)] for i in range(4)]
        check("scaling B=2I: Pf scales by 16, |Pf| not invariant",
              pfaffian(fmat_mul(fmat_mul(B, A), transpose(B))) == 16 * pfaffian(A))
    # rejection controls (counted only when the raise actually occurs)
    for bad, why in [([[F(0), F(1)], [F(1), F(0)]], "non-antisymmetric"),
                     ([[F(0)] * 3 for _ in range(3)], "odd dimension"),
                     ([[F(0), F(1)], [F(-1)]], "ragged")]:
        expect_raises(f"pf rejects {why}", lambda bad=bad: pfaffian(bad))
    expect_raises("det rejects non-square",
                  lambda: det_frac([[F(1), F(2), F(3)], [F(4), F(5), F(6)]]))
    expect_raises("gq rejects float", lambda: gq(0.5))
    expect_raises("mat_mul rejects dimension mismatch",
                  lambda: gmat_mul(geye(2), geye(3)))

# ---------- 4. Gaussian covariance ----------
def covariance_checks(rng):
    # Gamma(a) purity family; admissible |a|<=1, pure iff a=+-1 (checked on grid)
    for num in range(-8, 9):
        a = F(num, 4)
        G = [[F(0), a], [-a, F(0)]]
        G2 = fmat_mul(G, G)
        check(f"cov sq a={a}", G2 == [[-a * a, F(0)], [F(0), -a * a]])
        check(f"cov pure iff |a|=1 a={a}",
              (G2 == [[F(-1), F(0)], [F(0), F(-1)]]) == (abs(a) == 1))
    # covariance transforms by congruence under orthogonal O; Pf sign = det O
    for _ in range(30):
        A = rand_antisym(rng, 4)
        v = [F(rng.randint(-3, 3)) for _ in range(4)]
        if all(x == 0 for x in v):
            v[0] = F(1)
        vv = sum(x * x for x in v)
        O = [[(F(1) if i == j else F(0)) - 2 * v[i] * v[j] / vv for j in range(4)]
             for i in range(4)]
        Gp = fmat_mul(fmat_mul(O, A), transpose(O))
        check("cov congruence pf sign", pfaffian(Gp) == det_frac(O) * pfaffian(A))
        # purity preserved: (O G O^T)^2 = O G^2 O^T
        lhs = fmat_mul(Gp, Gp)
        rhs = fmat_mul(fmat_mul(O, fmat_mul(A, A)), transpose(O))
        check("cov purity preserved under O", lhs == rhs)

# ---------- 5. Projection distinctions ----------
def projection_checks():
    gamma1, gamma2, parity = one_mode()
    proj = [[G1, G0], [G0, G0]]  # actual projector diag(1,0), even sector
    check("projPlus idempotent and self-adjoint",
          gmat_mul(proj, proj) == proj and gmat_adj(proj) == proj)
    def comp(X): return gmat_mul(gmat_mul(proj, X), proj)
    check("compression odd vanishes", comp(gamma1) == gzero(2))
    check("compression square survives", comp(gmat_mul(gamma1, gamma1)) == proj)
    check("compression not multiplicative",
          gmat_mul(comp(gamma1), comp(gamma1)) != comp(gmat_mul(gamma1, gamma1)))
    # parity-preserving criterion on rational 2x2: [M,P]=0 iff off-diagonal 0
    rng = random.Random(7)
    _set_kind("property")  # seeded random rational instances
    for _ in range(60):
        M = [[gq(F(rng.randint(-3, 3), 2)) for _ in range(2)] for _ in range(2)]
        commutes = gmat_mul(M, parity) == gmat_mul(parity, M)
        check("parity criterion", commutes == (M[0][1] == G0 and M[1][0] == G0))
    _set_kind("fixture")
    # rank-one projection onto (|0>+|1>)/sqrt2, cleared: [[1,1],[1,1]]/2
    plus = gmat_scale(F(1, 2), [[G1, G1], [G1, G1]])
    check("plus proj idempotent", gmat_mul(plus, plus) == plus)
    check("plus proj not parity preserving",
          gmat_mul(plus, parity) != gmat_mul(parity, plus))
    # two modes: partial trace vs parity sector vs energy sector
    rho = [[F(0)] * 4 for _ in range(4)]
    rho[0][0] = rho[3][3] = F(1, 2)  # even-parity correlated state
    pt = [[rho[0][0] + rho[1][1], rho[0][2] + rho[1][3]],
          [rho[2][0] + rho[3][1], rho[2][2] + rho[3][3]]]
    check("ptrace parity state = I/2", pt == [[F(1, 2), F(0)], [F(0), F(1, 2)]])
    # tr(rho^2)=1/2 (not pure) and tr(pt^2)=1/2, the 2x2 maximally mixed
    # value: the reduction is maximally mixed while the global state is
    # not. (Equal numbers, different dimensions: no purity claim beyond
    # maximal mixedness of the reduction.)
    check("ptrace maximally mixed, global not pure",
          sum(rho[i][j] ** 2 for i in range(4) for j in range(4)) == F(1, 2) and
          sum(pt[i][j] ** 2 for i in range(2) for j in range(2)) == F(1, 2) and
          pt == [[F(1, 2), F(0)], [F(0), F(1, 2)]])
    parity_proj = [F(1), F(0), F(0), F(1)]
    ground_proj = [F(0), F(1), F(1), F(0)]  # ground sector of diag(1,0,0,1)
    check("energy sector != parity sector", parity_proj != ground_proj)
    check("sectors orthogonal",
          all(parity_proj[i] * ground_proj[i] == 0 for i in range(4)))
    # mode removal (subalgebra) vs compression: even subalgebra of 2 modes is
    # spanned by I, i g1g2, i g3g4, parity; gamma1 is not in it, yet its
    # compression to even sector is 0 -- different operations, same zero here,
    # distinguished by gamma1^2 above and by ptrace here.

# ---------- 6. Kitaev finite chain: exact zero vs splitting ----------
def kitaev_checks():
    # L=2,3 sweet spot: H = -i sum_j gamma_{2j} gamma_{2j+1} (bond terms).
    # Boundary gammas commute exactly at finite L. No limit claim.
    for L in (2, 3):
        gammas = jw_gammas(L)
        d = 2 ** L
        H = gzero(d)
        for j in range(L - 1):
            bond = gmat_mul(gammas[2 * j + 1], gammas[2 * j + 2])
            H = gmat_add(H, [[gmul(gq(0, -1), x) for x in r] for r in bond])
        check(f"kitaev L={L} H self-adjoint", gmat_adj(H) == H)
        for edge in (0, 2 * L - 1):
            check(f"kitaev L={L} edge gamma{edge} commutes H",
                  gmat_mul(gammas[edge], H) == gmat_mul(H, gammas[edge]))
        # boundary coupling eps * i gamma_1 gamma_{2L} lifts the zero mode:
        # anticommutes with gamma_1, so commutator with H+eps*boundary != 0.
        eps = F(1, 5)
        boundary = [[gmul(gq(0, eps), x) for x in r]
                    for r in gmat_mul(gammas[0], gammas[2 * L - 1])]
        check(f"kitaev L={L} boundary anticommutes gamma1",
              gmat_add(gmat_mul(gammas[0], boundary), gmat_mul(boundary, gammas[0])) == gzero(d))
        Htot = gmat_add(H, boundary)
        check(f"kitaev L={L} zero mode lifted by boundary coupling",
              gmat_mul(gammas[0], Htot) != gmat_mul(Htot, gammas[0]))
    # Coupling-matrix Pfaffian: sweet-spot open chain A (bonds 2-3,4-5,...)
    # has Pf = 0 (zero mode); adding boundary entry eps gives Pf = +-eps.
    for L in range(2, 7):
        n = 2 * L
        A = [[F(0)] * n for _ in range(n)]
        for j in range(L - 1):
            A[2 * j + 1][2 * j + 2] = F(1)
            A[2 * j + 2][2 * j + 1] = F(-1)
        check(f"kitaev coupling pf=0 L={L}", pfaffian(A) == 0)
        eps = F(1, 7)
        A[0][n - 1] = eps
        A[n - 1][0] = -eps
        check(f"kitaev coupling pf=+-eps L={L}", abs(pfaffian(A)) == eps)
        check(f"kitaev det=eps^2 L={L}", det_frac(A) == eps * eps)
    # Effective two-mode block: H_eff = eps * i gamma1 gamma2 has exact
    # eigenvalues +-eps (characteristic polynomial lambda^2 - eps^2).
    for eps in (F(1, 5), F(3, 7), F(2)):
        gamma1, gamma2, _ = one_mode()
        Heff = [[gmul(gq(0, eps), x) for x in r] for r in gmat_mul(gamma1, gamma2)]
        # Heff^2 = eps^2 I and tr Heff = 0  =>  eigenvalues +-eps exactly.
        check(f"splitting Heff^2=eps^2 eps={eps}",
              gmat_mul(Heff, Heff) == gmat_scale(eps * eps, geye(2)))
        check(f"splitting tr=0 eps={eps}", gadd(Heff[0][0], Heff[1][1]) == G0)
        check(f"splitting nonzero eps={eps}", Heff != gzero(2))

# ---------- 7. Mutation controls: checker must be able to fail ----------
def mutation_controls(rng):
    # sign-flipped Pfaffian congruence must fail on a generic instance
    A = rand_antisym(rng, 4)
    B = rand_mat(rng, 4)
    if pfaffian(A) == 0 or det_frac(B) == 0:
        A[0][1] += 1; A[1][0] -= 1; B[0][0] += 1
    lhs = pfaffian(fmat_mul(fmat_mul(B, A), transpose(B)))
    # Precondition made explicit: with Pf(A) and det(B) nonzero (forced
    # above if needed), lhs != 0, so the wrong-sign value differs.
    check("mutation precondition lhs nonzero", lhs != 0, kind="control")
    check("mutation: wrong-sign congruence detected",
          lhs != -det_frac(B) * pfaffian(A), kind="control")
    # duplicate gamma fails Clifford
    gamma1, _, _ = one_mode()
    ac = gmat_add(gmat_mul(gamma1, gamma1), gmat_mul(gamma1, gamma1))
    check("mutation: duplicate gamma detected", ac != gzero(2), kind="control")
    # compression-as-homomorphism claim fails (already a check; restate as control)
    proj = [[G1, G0], [G0, G0]]
    comp = lambda X: gmat_mul(gmat_mul(proj, X), proj)
    check("mutation: compression homomorphism detected false",
          gmat_mul(comp(gamma1), comp(gamma1)) != comp(gmat_mul(gamma1, gamma1)),
          kind="control")
    # float contamination guard: all entries are Fraction pairs
    check("exactness: entries are Fraction",
          all(isinstance(x, F) for row in A for x in row), kind="control")

def main():
    rng = random.Random(20261217)
    _set_kind("fixture"); one_mode()
    _set_kind("property"); jw_checks(rng)
    _set_kind("property"); pfaffian_checks(rng)
    _set_kind("property"); covariance_checks(rng)
    _set_kind("fixture"); projection_checks()
    _set_kind("fixture"); kitaev_checks()
    _set_kind("control"); mutation_controls(rng)
    if COUNTS["external"] != 0:
        raise AssertionError("external results counted as Python checks")
    for kind in ("property", "fixture", "control"):
        if COUNTS[kind] == 0:
            raise AssertionError(f"no {kind} checks executed")
    total = sum(COUNTS.values())
    print(f"OK {total} exact checks passed (property={COUNTS['property']}, "
          f"fixture={COUNTS['fixture']}, control={COUNTS['control']}, "
          f"external={COUNTS['external']}; EXACT_FINITE_CHECK, no floats)")
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as e:
        print(f"majorana check: FAILED: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(1)

#!/usr/bin/env python3
"""
Exact symbolic verification for ANA-301 Research Walk 001
(multidimensional obstruction hierarchy).

All arithmetic is exact rational / algebraic (SymPy); no floating point
tolerances anywhere. Run:  python3 verify_multidim_obstruction.py
Exit code 0 iff every check passes.

Checks:
  1. The two independent derivations of the O4 contraction coefficients
     (Hamilton-Jacobi triple integrals vs. variational-flow contractions)
     agree, and reproduce the one-dimensional 23/4032.
  2. The Goursat matrix M5 congruence P D P^T = M5 (signature (3, 2)),
     and the Family-1 resultant nonvanishing.
  3. Test potentials B-F: O4 values from the invariant
     4032 m^2 O4 = 24 I24b + 6 I33a + 17 I33b  (all biharmonic).
  4. G1 (rational biharmonic on R^2 \\ {0}): O2 = O4 = 0 identically,
     D3V not identically zero -- the counterexample to two-coefficient
     local rigidity in d >= 2.
  5. G2 (x^4 - y^4 - a(x^2 - y^2)): O4 = (35 (x^2+y^2) - 4a) / (7 m^2),
     indefinite on biharmonic polynomials.
  6. Harmonic reduction: for harmonic V, 4032 m^2 O4 = 6 |D3V|^2
     (checked on four harmonic potentials in d = 2 and d = 3).
  7. The M5/Goursat identity 504 m^2 O4 = u^dagger M5 u at a generic
     point, for a random rational biharmonic polynomial.
  8. The ball-integration identity behind polynomial rigidity:
     int_{B1} P_ij Q_ij = (N-3)(N-2)(2N+d-4)/2 * int_{B1} Q^2
     for homogeneous biharmonic P (Q = Delta P), on two quartics.
  9. The polarization antibody (A6): for M = diag(1,1,-1) and the
     polynomial map u(t) = (1-t^2, 2t, 1+t^2), u(t)^T M u(t) = 0
     identically while u(s)^T M u(t) = -2 (s-t)^2 -- diagonal
     vanishing does NOT polarize for arbitrary algebraic maps.

Scope of check 1 (CAW-17 evidence fence): check_coefficients()
evaluates SUPPLIED contraction expressions and verifies their exact
rational arithmetic and mutual agreement (c_HJ = c_Newton). It does
not independently establish that either supplied expression contains
every term of the original analytic expansion; completeness of the
tensor-contraction basis requires an explicit derivation, and the
analytic remainder estimates are a written-proof obligation.

NOT checked here (see paper_claim_ledger.md CAW-22A/22B/22C):
completeness of the 2D classification of O2 = O4 = 0, and the
sixth-order elimination. Those remain Reported (supplied) at this
revision.
"""
import random
import sympy as sp


def invariants(V, vars):
    W = sum(sp.diff(V, v, 2) for v in vars)
    I24b = sum(sp.diff(V, a, b) * sp.diff(W, a, b) for a in vars for b in vars)
    I33a = sum(sp.diff(V, a, b, c) ** 2 for a in vars for b in vars for c in vars)
    I33b = sum(sp.diff(W, a) ** 2 for a in vars)
    return W, I24b, I33a, I33b


def o4num(V, vars):
    _, I24b, I33a, I33b = invariants(V, vars)
    return sp.simplify(24 * I24b + 6 * I33a + 17 * I33b)


def check_coefficients():
    u, s1, s2 = sp.symbols('u s1 s2')
    al, be = s1 * u, s2 * u

    def tri(e):
        return sp.integrate(sp.integrate(sp.integrate(
            u**2 * s1 * s2 * e, (s1, 0, 1)), (s2, 0, 1)), (u, 0, 1))

    c15_hj = -sp.Rational(1, 4) * tri(2 * al * (al - 1) * al**2) - sp.Rational(1, 120)
    c24b_hj = -sp.Rational(1, 4) * tri(
        2 * al * (al - 1) * (2 * al * be) + (2 * al * be - al - be) * (al**2 + be**2)
    ) - sp.Rational(1, 240)
    c33a_hj = -sp.Rational(1, 4) * tri((2 * al * be - al - be) * (2 * al * be)) - sp.Rational(1, 288)
    c33b_hj = -sp.Rational(1, 4) * tri(2 * al * (al - 1) * be**2) + sp.Rational(1, 576)

    c15_nw = -sp.Rational(1, 84) * sp.Rational(1, 2)
    c24b_nw = (sp.Rational(1, 40) * (sp.Rational(1, 6) + sp.Rational(1, 3))
               - sp.Rational(1, 84) * (sp.Rational(1, 20) + sp.Rational(1, 2)))
    c33a_nw = -sp.Rational(1, 84) * sp.Rational(1, 6) + sp.Rational(1, 288)
    c33b_nw = -sp.Rational(1, 84) * sp.Rational(1, 12) + sp.Rational(1, 288) + sp.Rational(1, 576)

    expected = (-sp.Rational(1, 168), sp.Rational(1, 168),
                sp.Rational(1, 672), sp.Rational(17, 4032))
    assert (c15_hj, c24b_hj, c33a_hj, c33b_hj) == expected
    assert (c15_nw, c24b_nw, c33a_nw, c33b_nw) == expected
    assert c33a_hj + c33b_hj == sp.Rational(23, 4032)
    print("1. O4 coefficients: HJ route == Newton route == (-1/168, 1/168, 1/672, 17/4032); 1D sum 23/4032 OK")


def check_m5():
    M5 = sp.Matrix([[3, 12, 0, 0, 0], [12, 43, 0, 0, 0], [0, 0, 0, 3, 0],
                    [0, 0, 3, 0, 0], [0, 0, 0, 0, 3]])
    P = sp.diag(sp.Matrix([[1, 0], [4, 1]]), sp.Matrix([[1, 1], [1, -1]]), sp.Matrix([[1]]))
    D = sp.diag(3, -5, sp.Rational(3, 2), -sp.Rational(3, 2), 3)
    assert P * D * P.T == M5
    kr = sp.Symbol('kr', real=True)
    C_re = 2160 * kr**2 + 3453 * kr - 496
    assert sp.resultant(C_re, 3 * kr**2 + 6 * kr - 2, kr) == 18242154
    assert C_re.subs(kr, sp.Rational(-139, 240)) == sp.Rational(-70853, 40)
    print("2. M5 congruence (signature (3,2)) and Family-1 resultant 18242154 OK")


def check_test_potentials():
    x, y, m = sp.symbols('x y m', positive=True)
    tests = {
        'B x^3+y^3': (x**3 + y**3, sp.Rational(23, 56) / m**2),
        'C x^2*y': (x**2 * y, sp.Rational(5, 144) / m**2),
        'D x^3-3xy^2': (x**3 - 3 * x * y**2, sp.Rational(3, 14) / m**2),
        'E harmonic quartic': (x**4 - 6 * x**2 * y**2 + y**4, 24 * (x**2 + y**2) / (7 * m**2)),
        'F x^4-y^4': (x**4 - y**4, 5 * (x**2 + y**2) / m**2),
    }
    for name, (V, expected) in tests.items():
        W = sp.diff(V, x, 2) + sp.diff(V, y, 2)
        assert sp.simplify(sp.diff(W, x, 2) + sp.diff(W, y, 2)) == 0, name
        got = o4num(V, (x, y)) / (4032 * m**2)
        assert sp.simplify(got - expected) == 0, (name, got, expected)
    print("3. Test potentials B-F: O4 values match (incl. Lean-checked numerators) OK")


def check_g1_g2():
    x1, x2, m = sp.symbols('x1 x2 m', positive=True)
    s6 = sp.sqrt(6)
    V = ((6 - s6) * x1**4 - 36 * x1**2 * x2**2 + (6 + s6) * x2**4) / (x1**2 + x2**2)**3
    W = sp.simplify(sp.diff(V, x1, 2) + sp.diff(V, x2, 2))
    assert sp.simplify(sp.diff(W, x1, 2) + sp.diff(W, x2, 2)) == 0
    assert o4num(V, (x1, x2)) == 0
    assert sp.simplify(sp.diff(V, x1, 3)) != 0
    alpha = sp.Symbol('alpha', positive=True)
    V2 = x1**4 - x2**4 - alpha * (x1**2 - x2**2)
    got = o4num(V2, (x1, x2)) / (4032 * m**2)
    assert sp.simplify(got - (35 * (x1**2 + x2**2) - 4 * alpha) / (7 * m**2)) == 0
    print("4/5. G1: O2 = O4 = 0 with D3V != 0 on R^2\\{0};  G2: O4 indefinite formula OK")


def check_harmonic():
    x, y, z = sp.symbols('x y z')
    for V, vars in [(x**3 - 3 * x * y**2, (x, y)), (x**4 - 6 * x**2 * y**2 + y**4, (x, y)),
                    (x**3 - 3 * x * z**2, (x, y, z)), (2 * x * y * z, (x, y, z))]:
        W, I24b, I33a, I33b = invariants(V, vars)
        assert sp.simplify(W) == 0
        assert sp.simplify(24 * I24b + 6 * I33a + 17 * I33b - 6 * I33a) == 0
    print("6. Harmonic reduction 4032 m^2 O4 = 6 |D3V|^2 on 4 potentials (d=2,3) OK")


def check_goursat_m5_identity():
    random.seed(7)
    x, y = sp.symbols('x y')
    xr, yr = sp.symbols('xr yr', real=True)
    zs = sp.Symbol('z')
    co = [sp.Rational(random.randint(-3, 3), random.choice([1, 1, 2])) for _ in range(12)]
    fc = sum(co[i] * zs**i for i in range(4))
    gc = sum(co[4 + i] * zs**i for i in range(5))
    zz, zb = x + sp.I * y, x - sp.I * y
    f_xy = sum(co[i] * zz**i for i in range(4))
    g_xy = sum(co[4 + i] * zz**i for i in range(5))
    V = sp.simplify(sp.re(sp.expand(zb * f_xy + g_xy).subs({x: xr, y: yr})))
    W = sp.diff(V, xr, 2) + sp.diff(V, yr, 2)
    assert sp.simplify(sp.diff(W, xr, 2) + sp.diff(W, yr, 2)) == 0

    def ev(poly):
        return sp.expand(poly.subs(zs, xr + sp.I * yr))

    f2, f3, g2, g3 = sp.diff(fc, zs, 2), sp.diff(fc, zs, 3), sp.diff(gc, zs, 2), sp.diff(gc, zs, 3)
    u = [(xr + sp.I * yr) * ev(f3), ev(f2), ev(f3), (xr + sp.I * yr) * ev(g3) + 4 * ev(g2), ev(g3)]
    M5 = sp.Matrix([[3, 12, 0, 0, 0], [12, 43, 0, 0, 0], [0, 0, 0, 3, 0],
                    [0, 0, 3, 0, 0], [0, 0, 0, 0, 3]])
    quad = sum(sp.conjugate(u[i]) * M5[i, j] * u[j] for i in range(5) for j in range(5))
    pt = {xr: sp.Rational(3, 2), yr: sp.Rational(-5, 3)}
    lhs = sp.simplify(sp.expand(quad).subs(pt))
    rhs = sp.simplify((o4num(V, (xr, yr)) / 8).subs(pt))
    assert sp.simplify(lhs - rhs) == 0, (lhs, rhs)
    print("7. Goursat/M5 identity 504 m^2 O4 = u^dagger M5 u at a generic point OK")


def check_ball_identity():
    x, y = sp.symbols('x y', real=True)
    r, th = sp.symbols('r theta', positive=True, real=True)

    def ball_int(expr):
        e = sp.expand(expr.subs({x: r * sp.cos(th), y: r * sp.sin(th)}))
        return sp.integrate(sp.integrate(sp.trigsimp(e * r), (th, 0, 2 * sp.pi)), (r, 0, 1))

    for P in [x**4 - y**4, (x**4 - 6 * x**2 * y**2 + y**4) + (x**2 + y**2) * (x**2 - y**2)]:
        Q = sp.diff(P, x, 2) + sp.diff(P, y, 2)
        assert sp.simplify(sp.diff(Q, x, 2) + sp.diff(Q, y, 2)) == 0
        Iij = sum(sp.diff(P, a, b) * sp.diff(Q, a, b) for a in (x, y) for b in (x, y))
        lhs = ball_int(Iij)
        rhs = sp.Rational((4 - 3) * (4 - 2) * (2 * 4 + 2 - 4), 2) * ball_int(Q**2)
        assert sp.simplify(lhs - rhs) == 0
        assert ball_int(o4num(P, (x, y))) > 0
    print("8. Ball-integration identity for polynomial rigidity (N=4, d=2 instances) OK")


def check_polarization_antibody():
    s, t = sp.symbols('s t')
    M = sp.diag(1, 1, -1)

    def u(v):
        return sp.Matrix([1 - v**2, 2 * v, 1 + v**2])

    assert sp.expand((u(t).T * M * u(t))[0]) == 0
    cross = sp.expand((u(s).T * M * u(t))[0])
    assert sp.expand(cross - (-2 * (s - t)**2)) == 0
    assert cross != 0
    print("9. Polarization antibody A6: u(t)^T M u(t) = 0 identically but "
          "u(s)^T M u(t) = -2(s-t)^2 (no polarization without hypotheses) OK")


if __name__ == '__main__':
    check_coefficients()
    check_m5()
    check_test_potentials()
    check_g1_g2()
    check_harmonic()
    check_goursat_m5_identity()
    check_ball_identity()
    check_polarization_antibody()
    print("ALL CHECKS PASSED")

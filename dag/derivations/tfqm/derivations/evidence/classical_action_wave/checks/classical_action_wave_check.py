#!/usr/bin/env python3
"""Independent exact check for the classical-action wave construction (Lohmiller and Slotine,
Proc. R. Soc. A 482: 20250413, 2026, Lemma 3.1 and Theorem 3.2).

AuthorityEffect: None. This script imports no repository code. Every comparison is exact symbolic
simplification with SymPy; no floating point is used.

Checks:
 1. The one- and three-dimensional residual identity
    a * S[a e^{i phi/hbar}] = e^{i phi/hbar} (i hbar C - a^2 H + hbar^2/m a Lap a),
    with S, H, C twice the Schrodinger and Hamilton-Jacobi residuals and the continuity residual,
    for arbitrary functions a, phi, V (the statement of the Lean module ClassicalActionWave).
 2. Cases the paper treats where Lap a = 0, so the construction is exact: 1D point source,
    3D point hole (a = 1/r), constant amplitude (particle in a box), harmonic-oscillator point
    source.
 3. Counterexamples where both classical equations hold and Schrodinger fails: a Gaussian
    ensemble at rest, the same ensemble moving with fixed momentum, a stationary outgoing radial
    ansatz in 2D (a = r^(-1/2), phi = p r - p^2 t/2m, not the free 2D kernel), and a local classical
    evolution that starts from constant amplitude and zero phase (a = 1/(1 + c x t^2),
    phi = lambda t x^3, c = 3 lambda/2m); the exact spreading Gaussian is shown to differ.
    The free 2D initial-position kernel (a = 1/t, phi = m r^2/2t) is exact for t > 0, and a
    nonquadratic potential can carry an exact branch (a = 1, phi = lambda (x^3 - 3 x y^2),
    V = -9 lambda^2 (x^2 + y^2)^2 / 2m): the criterion depends on the amplitude, not on the
    degree of the potential.
 3a. Both counterexamples meet the printed premises of Lemma 3.1: phi is the action field of
    Theorem 2.4 for one defined initial quantity (p_o = 0) and the density equals the path
    integral (2.6) along the extremal paths (2.4).
 3b. Branch sums: two non-exact branches (a = 2 + cos x and a = 2 - cos x, phi = 0, V = 0) whose
    residuals cancel, so exactness of every branch is sufficient but not necessary for the sum.
 3c. The chain rule for an amplitude composed with a position-dependent time, as written in the
    second comment arXiv:2606.05197: Lap R(T) = R''(T)|grad T|^2 + R'(T) Lap T.
 4. Example 3.8 (step barrier): the printed matching conditions
    (p0/M) rho0 = (p0/M) rhoT + (pT/M) rhoR,  (rhoT + 2 rhoR) (p0/M)^2 = (rho0 + rhoR) (p0/M)^2
    = ((p0/M)^2 + (pT/M)^2) rhoT
    force rho0 = rhoR = rhoT = 0 when 0 < pT < p0; the textbook coefficients obtained from continuity of
    psi and psi' at x = 0 violate them and satisfy the flux balance p0 rho0 = p0 rhoR + pT rhoT instead;
    below the barrier no real nonnegative amplitudes satisfy the matching.
 5. Example 3.7: the four equal-amplitude reflection branches with pL/hbar = pi k sum to
    4 cos(pi k x/L) cos(pi k x0/L), not the Dirichlet eigenfunction product sin * sin; a sign -1 per
    wall reflection must be supplied to vanish at the walls.
 6. Quaternion actions: for A(s) = (pi/2)(cos s i + sin s j), d/ds exp(A) differs from both
    A'(s) exp(A) and exp(A) A'(s), so the scalar chain rule used for quaternion actions fails
    when the action direction is not constant.
"""
from __future__ import annotations

import json
import sys

import sympy as sp
from sympy.algebras.quaternion import Quaternion

x, y, z, t = sp.symbols("x y z t", real=True)
h, m = sp.symbols("hbar m", positive=True)
I = sp.I
results: list[dict] = []


def record(name: str, ok: bool, detail: str = "") -> None:
    results.append({"check": name, "passed": bool(ok), "detail": detail})


def zero(expr) -> bool:
    return sp.simplify(sp.expand(expr)) == 0


def residuals(a, phi, V, coords):
    E = sp.exp(I * phi / h)
    psi = a * E
    lap = lambda f: sum(sp.diff(f, c, 2) for c in coords)
    S = 2 * I * h * sp.diff(psi, t) + h**2 / m * lap(psi) - 2 * V * psi
    H = 2 * sp.diff(phi, t) + sum(sp.diff(phi, c) ** 2 for c in coords) / m + 2 * V
    C = sp.diff(a**2, t) + sum(sp.diff(a**2 * sp.diff(phi, c), c) for c in coords) / m
    return E, S, H, C, lap(a)


# 1. Identity for arbitrary functions.
for coords in ((x,), (x, y, z)):
    a = sp.Function("a")(*coords, t)
    phi = sp.Function("phi")(*coords, t)
    V = sp.Function("V")(*coords, t)
    E, S, H, C, lap_a = residuals(a, phi, V, coords)
    lhs = a * S
    rhs = E * (I * h * C - a**2 * H + h**2 / m * a * lap_a)
    record(f"identity_{len(coords)}d", zero((lhs - rhs) / E), "a*S - E*(i h C - a^2 H + h^2/m a Lap a) = 0")


def case(name, a, phi, V, coords, expect_exact):
    E, S, H, C, lap_a = residuals(a, phi, V, coords)
    hj, co = zero(H), zero(C)
    sch = zero(S / E)
    ok = hj and co and (sch == expect_exact)
    record(name, ok, f"HJ={hj} continuity={co} schrodinger={sch} expected_schrodinger={expect_exact}"
           f" residual*a/E={sp.simplify(a * S / E)}")


# 2. Exact cases (Lap a = 0).
case("point_source_1d", t ** sp.Rational(-1, 2), m * x**2 / (2 * t), 0, (x,), True)
r3 = sp.sqrt(x**2 + y**2 + z**2)
p, w = sp.symbols("p omega", positive=True)
case("point_hole_3d", 1 / r3, p * r3 - p**2 / (2 * m) * t, 0, (x, y, z), True)
case("constant_amplitude_1d", sp.Integer(1), p * x - p**2 / (2 * m) * t, 0, (x,), True)
x0 = sp.symbols("x0", real=True)
phi_ho = m * w / (2 * sp.sin(w * t)) * ((x**2 + x0**2) * sp.cos(w * t) - 2 * x * x0)
case("oscillator_point_source_1d", sp.sin(w * t) ** sp.Rational(-1, 2), phi_ho, m * w**2 * x**2 / 2, (x,), True)

# 3. Counterexamples (both classical equations hold, Lap a != 0).
s = sp.symbols("sigma", positive=True)
gauss = sp.exp(-x**2 / (4 * s**2))
case("gaussian_ensemble_at_rest", gauss, sp.Integer(0), 0, (x,), False)
case("gaussian_ensemble_fixed_momentum", gauss.subs(x, x - p * t / m), p * x - p**2 / (2 * m) * t, 0, (x,), False)
r2 = sp.sqrt(x**2 + y**2)
case("stationary_outgoing_radial_2d", r2 ** sp.Rational(-1, 2), p * r2 - p**2 / (2 * m) * t, 0, (x, y), False)
case("free_kernel_2d", 1 / t, m * (x**2 + y**2) / (2 * t), 0, (x, y), True)
lam = sp.symbols("lambda", positive=True)
case("cubic_potential_exact_branch_2d", sp.Integer(1), lam * (x**3 - 3 * x * y**2),
     -9 * lam**2 / (2 * m) * (x**2 + y**2) ** 2, (x, y), True)
c_rate = 3 * lam / (2 * m)
a_cs = 1 / (1 + c_rate * x * t**2)
case("constant_start_classical_evolution", a_cs, lam * t * x**3,
     -lam * x**3 - 9 * lam**2 * t**2 * x**4 / (2 * m), (x,), False)
E_cs, S_cs, _, _, _ = residuals(a_cs, lam * t * x**3, -lam * x**3 - 9 * lam**2 * t**2 * x**4 / (2 * m), (x,))
closed = h**2 * c_rate**2 * t**4 / (m * (1 + c_rate * x * t**2) ** 3)
value = sp.nsimplify(sp.simplify((S_cs / (2 * E_cs)).subs({x: 1, t: 1, m: 1, h: 1, lam: 1})))
record("constant_start_residual_closed_form",
       zero(S_cs / (2 * E_cs) - closed) and value == sp.Rational(18, 125)
       and a_cs.subs(t, 0) == 1 and (lam * t * x**3).subs(t, 0) == 0,
       f"R/E = hbar^2 c^2 t^4 / (m (1 + c x t^2)^3); at x = t = m = hbar = lambda = 1 it is {value}; "
       "a(x,0) = 1, phi(x,0) = 0; valid where 1 + c x t^2 > 0")

# 3a. Premises of Lemma 3.1 for the two counterexamples: the density is the source's path integral
# (2.6), rho(x_j(t), t) = rho_0 exp(-int_0^t Lap(phi)/m d theta) along the extremal paths (2.4),
# m dx/dt = grad phi, started from the initial action phi(x, 0) of Theorem 2.4.
theta, xs = sp.symbols("theta x_s", real=True)
# Gaussian ensemble with fixed momentum p (p = 0 is the ensemble at rest): phi = p x - p^2 t/2m,
# paths x(t) = x_s + p t/m, Lap phi = 0, so (2.6) keeps rho_0(x_s) along every path.
def gaussian_premises(mom):
    phi_g = mom * x - mom**2 / (2 * m) * t
    path_g = xs + mom * t / m
    on_path = zero(m * sp.diff(path_g, t) - sp.diff(phi_g, x).subs(x, path_g))
    rho_26_g = gauss.subs(x, xs) ** 2 * sp.exp(-sp.integrate(
        (sp.diff(phi_g, x, 2) / m).subs(x, path_g).subs(t, theta), (theta, 0, t)))
    field = (gauss.subs(x, x - mom * t / m) ** 2).subs(x, path_g)
    return on_path and zero(rho_26_g - field) and sp.integrate(gauss**2, (x, -sp.oo, sp.oo)).is_finite


record("gaussian_density_is_path_integral_2_6", gaussian_premises(sp.Integer(0)) and gaussian_premises(p),
       "paths x(t) = x_s + p t/m solve m dx/dt = d phi/dx; (2.6) gives rho = exp(-x_s^2/2 sigma^2) along "
       "each path, equal to the field rho at (x(t), t); rho_0 is normalizable; only p_o is defined initially")
# Constant start: phi(x, 0) = 0 (p_o = 0 at every x_o), rho_0 = 1; the path through x_s solves
# m dx/dt = 3 lambda t x^2, i.e. x(t) = x_s/(1 - c x_s t^2).
path = xs / (1 - c_rate * xs * t**2)
phi_cs = lam * t * x**3
path_ok = zero(m * sp.diff(path, t) - sp.diff(phi_cs, x).subs(x, path))
rate = (sp.diff(phi_cs, x, 2) / m).subs(x, path)  # Lap(phi)/m on the path, a function of t
integral = sp.integrate(rate.subs(t, theta), (theta, 0, t), conds="none")
rho_26 = sp.exp(-integral)
rho_field = (a_cs**2).subs(x, path)
record("constant_start_density_is_path_integral_2_6",
       path_ok and zero(sp.simplify(rho_26 - rho_field)) and phi_cs.subs(t, 0) == 0,
       f"path x(t) = x_s/(1 - c x_s t^2) solves m dx/dt = d phi/dx; (2.6) gives {sp.simplify(rho_26)} "
       "= a^2 along the path, from rho_0 = 1; rho_0 = 1 is normalizable only on a bounded interval")

# 3c. The chain rule in the second comment (arXiv:2606.05197, eq. 2): for an amplitude composed with a
# position-dependent time T(x, y, t), Lap R(T) = R''(T) |grad T|^2 + R'(T) Lap T, so Lap a = 0 needs
# that combination to vanish; it is not automatic when grad T != 0.
Rf = sp.Function("R")
Tf = sp.Function("T")(x, y, t)
u = sp.symbols("u")
lap_composed = sp.diff(Rf(Tf), x, 2) + sp.diff(Rf(Tf), y, 2)
chain = (sp.diff(Rf(u), u, 2).subs(u, Tf) * (sp.diff(Tf, x) ** 2 + sp.diff(Tf, y) ** 2)
         + sp.diff(Rf(u), u).subs(u, Tf) * (sp.diff(Tf, x, 2) + sp.diff(Tf, y, 2)))
example = (sp.diff(sp.exp(-x**2 - y**2 - t), x, 2) + sp.diff(sp.exp(-x**2 - y**2 - t), y, 2))
record("composed_time_chain_rule",
       zero(sp.simplify(lap_composed.doit() - chain.doit())) and not zero(example),
       "Lap R(T) - (R''(T)|grad T|^2 + R'(T) Lap T) = 0 for arbitrary R, T; with R = exp(-u), "
       "T = x^2 + y^2 + t the Laplacian is nonzero")

# 3b. Branch residuals can cancel.
_, S1, H1, C1, _ = residuals(2 + sp.cos(x), sp.Integer(0), 0, (x,))
_, S2, H2, C2, _ = residuals(2 - sp.cos(x), sp.Integer(0), 0, (x,))
_, S12, _, _, _ = residuals(sp.Integer(4), sp.Integer(0), 0, (x,))
record("branch_residuals_cancel",
       all(zero(e) for e in (H1, C1, H2, C2, S12, S1 + S2)) and not zero(S1) and not zero(S2),
       f"S[2 + cos x] = {sp.simplify(S1)}, S[2 - cos x] = {sp.simplify(S2)}, S[4] = 0 (S is twice the residual)")

# The exact spreading Gaussian solves Schrodinger; the construction's wave does not spread.
q = 1 + I * h * t / (2 * m * s**2)
psi_true = q ** sp.Rational(-1, 2) * sp.exp(-x**2 / (4 * s**2 * q))
sch_true = I * h * sp.diff(psi_true, t) + h**2 / (2 * m) * sp.diff(psi_true, x, 2)
dens_true0 = sp.simplify(sp.Abs(psi_true.subs(x, 0)) ** 2)
record("spreading_gaussian_solves_schrodinger", zero(sch_true / psi_true), "exact free solution")
record("spreading_gaussian_peak_decays", zero(dens_true0 - 1 / sp.sqrt(1 + h**2 * t**2 / (4 * m**2 * s**4))),
       f"|psi(0,t)|^2 = {dens_true0}; the construction gives |psi(0,t)|^2 = 1 for all t")

# 4. Step barrier, Example 3.8.
p0, pT, rho0 = sp.symbols("p0 pT rho0", positive=True)
rT, rR = sp.symbols("rhoT rhoR")
printed = [sp.Eq(p0 * rho0, p0 * rT + pT * rR),
           sp.Eq((rT + 2 * rR) * p0**2, (rho0 + rR) * p0**2),
           sp.Eq((rho0 + rR) * p0**2, (p0**2 + pT**2) * rT)]
sols = sp.solve(printed, [rT, rR], dict=True)
# With rho0 > 0 and generic 0 < pT, p0 the printed system has no solution: equations 1 and 2 give
# (p0 - pT) rhoR = 0, so rhoR = 0 and rhoT = rho0, and then equation 3 gives pT^2 rho0 = 0.
reduced = sp.solve(printed[:2], [rT, rR], dict=True)
record("step_printed_system_has_no_solution", sols == [] and reduced == [{rT: rho0, rR: 0}],
       f"printed system solved for (rhoT, rhoR): {sols}; first two equations alone: {reduced}")
swapped = [sp.Eq(p0 * rho0, pT * rT + p0 * rR), printed[1], printed[2]]
sols_sw = sp.solve(swapped, [rT, rR], dict=True)
record("step_corrected_flux_still_no_solution", sols_sw == [],
       f"with the first equation replaced by the flux balance p0 rho0 = pT rhoT + p0 rhoR: {sols_sw}")
r_qm, t_qm = (p0 - pT) / (p0 + pT), 2 * p0 / (p0 + pT)
num = {p0: 2, pT: 1, rho0: 1}
qm = {rT: t_qm**2 * rho0, rR: r_qm**2 * rho0}
first_lhs = (p0 * rho0).subs(num)
first_rhs = (p0 * rT + pT * rR).subs(qm).subs(num)
flux_ok = zero((p0 * rho0 - p0 * rR - pT * rT).subs(qm))
record("step_textbook_coefficients", flux_ok and first_lhs != first_rhs,
       f"textbook rhoR/rho0 = ((p0-pT)/(p0+pT))^2, rhoT/rho0 = (2p0/(p0+pT))^2 satisfy p0 rho0 = p0 rhoR + pT rhoT; "
       f"printed first equation at p0=2, pT=1: {first_lhs} vs {first_rhs}")
kappa = sp.symbols("kappa", positive=True)
s0, sR, sT = sp.symbols("s0 sR sT", nonnegative=True)
match = [sp.Eq(s0 + sR, sT), sp.Eq(sp.I * p0 * (s0 - sR), sp.I * (sp.I * kappa) * sT)]
ev = sp.solve(match, [s0, sR, sT], dict=True)
record("step_evanescent_real_amplitudes_fail", all(all(sp.simplify(v) == 0 for v in sol.values()) for sol in ev),
       f"continuity of psi and psi' with real nonnegative sqrt(rho) and pT = i kappa: {ev}")

# 5. Example 3.7, four reflection branches.
L_, k_ = sp.symbols("L k", positive=True)
xo = sp.symbols("x_o", real=True)
th = sp.pi * k_ / L_
paths = [x - xo, x + xo, 2 * L_ - (x + xo), 2 * L_ - (x - xo)]
ksub = {k_: 1}
equal = sum(sp.exp(I * th * dd) for dd in paths).subs(ksub)
signed = sum(sg * sp.exp(I * th * dd) for sg, dd in zip((1, -1, -1, 1), paths)).subs(ksub)
cc = (4 * sp.cos(sp.pi * x / L_) * sp.cos(sp.pi * xo / L_))
ss = (4 * sp.sin(sp.pi * x / L_) * sp.sin(sp.pi * xo / L_))
record("box_equal_amplitudes_give_cos_cos", zero(sp.expand_complex(equal - cc)) and not zero(equal.subs({x: 0, xo: 0})),
       "sum of exp(i pi k d/L) over the four paths = 4 cos(pi x/L) cos(pi x0/L) (k = 1); nonzero at the wall x = x0 = 0")
record("box_reflection_sign_gives_sin_sin", zero(sp.expand_complex(signed - ss)),
       "with a factor -1 per wall reflection the sum is 4 sin(pi x/L) sin(pi x0/L), which vanishes at the walls")

# 6. Quaternion chain rule.
sv = sp.symbols("s", real=True)
A = Quaternion(0, sp.pi / 2 * sp.cos(sv), sp.pi / 2 * sp.sin(sv), 0)
expA = Quaternion(0, sp.cos(sv), sp.sin(sv), 0)  # exp of a pure quaternion of norm pi/2
dA = Quaternion(0, sp.diff(A.b, sv), sp.diff(A.c, sv), 0)
d_expA = Quaternion(*[sp.diff(c, sv) for c in (expA.a, expA.b, expA.c, expA.d)])
left, right = dA * expA, expA * dA
comp = lambda q1, q2: all(zero(u - v) for u, v in zip((q1.a, q1.b, q1.c, q1.d), (q2.a, q2.b, q2.c, q2.d)))
exp_ok = comp(Quaternion(0, A.b, A.c, 0) * Quaternion(0, A.b, A.c, 0), Quaternion(-(sp.pi / 2) ** 2, 0, 0, 0))
record("quaternion_exp_closed_form", exp_ok, "A*A = -(pi/2)^2, so exp(A) = cos(pi/2) + A/(pi/2) sin(pi/2)")
record("quaternion_chain_rule_fails", (not comp(d_expA, left)) and (not comp(d_expA, right)),
       f"d/ds exp(A) = {d_expA}; A' exp(A) = {sp.simplify(left.a)} + {sp.simplify(left.d)} k; "
       f"exp(A) A' = {sp.simplify(right.a)} + {sp.simplify(right.d)} k")

passed = all(r["passed"] for r in results)
print(json.dumps({"authority_effect": "None", "passed": passed, "checks": results}, indent=1))
sys.exit(0 if passed else 1)

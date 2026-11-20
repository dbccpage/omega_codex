#!/usr/bin/env python3
"""Exact check of the normalised Gaussian counterexample to Lemma 3.1 as printed (Lohmiller and
Slotine, Proc. R. Soc. A 482: 20250413, 2026).

AuthorityEffect: None. This script imports no repository code. Every comparison is exact symbolic
simplification with SymPy; no floating point is used.

Why this file exists. The checks gaussian_ensemble_at_rest and gaussian_ensemble_fixed_momentum
of classical_action_wave_check.py use the amplitude exp(-x^2/(4 sigma^2)), whose density has
integral sigma sqrt(2 pi), not 1. The source asks for an initial density normalised to a
probability. This script checks the normalised function itself, so that the statement "the
Gaussian ensemble meets the normalisation premise" is about a density of integral 1.

Checks (sigma, m, hbar positive symbols; x, t real symbols):
 1. rho_0 = exp(-x^2/(2 sigma^2)) / (sigma sqrt(2 pi)) has integral 1 over the whole line.
 2. With a = sqrt(rho_0), phi = 0, V = 0: the Hamilton-Jacobi residual and the continuity
    residual are zero.
 3. The Schrodinger residual i hbar a_t + (hbar^2/2m) a_xx equals
    (hbar^2 / (8 m sigma^4)) (x^2 - 2 sigma^2) a, and is not the zero function
    (its value at x = 0 is -(hbar^2 / (4 m sigma^2)) a(0), which is negative).
 4. The same three facts for the ensemble moving with fixed momentum p (a translated rigidly,
    phi = p x - p^2 t / 2m).
 5. The density is the source's path integral (2.6) along the paths x(t) = x_s + p t/m.
 6. The exact free solution psi_t from the same normalised initial wave solves the Schrodinger
    equation and equals a at t = 0. Its density psi_t * conjugate(psi_t) is proved equal, for
    all real x and t and positive hbar, m, sigma, to the Gaussian of variance
    sigma^2 (1 + hbar^2 t^2 / (4 m^2 sigma^4)) by exact symbolic simplification, and by a second
    route that takes the modulus of the prefactor and the real part of the exponent separately.
    That proved density has integral 1 at every t and the peak value
    |psi_t(0)|^2 = (2 pi sigma^2)^(-1/2) (1 + hbar^2 t^2 / (4 m^2 sigma^4))^(-1/2).
    The constructed wave keeps |psi(0,t)|^2 = (2 pi sigma^2)^(-1/2).
    Two exact rational sample points are kept as a regression, not as the proof.
 7. One dimension, whole line: the integral of (u x + v)^2 over [-R, R] is
    2 R (R^2 u^2 + 3 v^2) / 3, which is not bounded in R unless u = v = 0. So an amplitude with
    zero second derivative on the whole line has no finite integral of its square unless it is
    zero. (The step from "not bounded in R" to "no normalised state" is the reader's; the check
    is the formula and its two coefficients.)

Negative controls:
 - the unnormalised density exp(-x^2/(2 sigma^2)) has integral sigma sqrt(2 pi), not 1 (for
   example at sigma = 1);
 - a wrong density that agrees with the true one at both sample points (the true density times
   1 + (x - 1/3)(x + 7/4)) passes the sample comparison and is refused by the symbolic equality.

Receipt. `--write-receipt PATH` writes a JSON record of this run bound to the SHA-256 of this
file's bytes (line endings normalised to LF), read once before anything runs and compared again at the end; a change in between
is refused and nothing is written. `--check-receipt PATH` reruns the checks and reports whether
the committed record is current: every field of the receipt equals the fresh one (same file
bytes, same assertion set, same results, same scope text), no field is missing and no field is added.
The two fields named in UNVERIFIED_METADATA (the Python and SymPy versions of the recorded run) are
the only exception: they record where the run happened, a rerun on another machine cannot reproduce
them, so they are required to be strings and are reported, not compared. The receipt lists them under
`unverified_metadata`. The assertion set is pinned in EXPECTED_CHECKS; a run that produces a
different list of check names fails.

Bound: explicit one-dimensional Gaussian families, two finite algebraic scope witnesses, one
identity for an unspecified complex action in one and three dimensions, and two explicit witnesses
for that identity (the gradient square is complex bilinear; the logarithm of a wave is local).
The stationary Gaussian and finite witnesses delimit the harmonicity and density-coefficient claims.
The complex-action identity relates the second-derivative equation of arXiv:2609.14480 to the
Schrodinger equation and to the pair H + Q = 0, C = 0; it checks no example of that paper.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import platform
import sys
from pathlib import Path

import sympy as sp

SCRIPT_NAME = "evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py"
EXPECTED_CHECKS = [
    "normalised_density_has_integral_one",
    "unnormalised_density_does_not_have_integral_one",
    "normalised_gaussian_at_rest_classical_equations",
    "normalised_gaussian_at_rest_schrodinger_residual",
    "normalised_gaussian_at_rest_density_is_path_integral_2_6",
    "normalised_gaussian_fixed_momentum_classical_equations",
    "normalised_gaussian_fixed_momentum_schrodinger_residual",
    "normalised_gaussian_fixed_momentum_density_is_path_integral_2_6",
    "spreading_solution_solves_schrodinger_from_the_same_wave",
    "spreading_density_equals_closed_form_for_all_x_and_t",
    "sample_points_agree_and_do_not_replace_the_proof",
    "spreading_density_has_integral_one_and_decaying_peak",
    "affine_amplitude_has_unbounded_square_integral",
    "stationary_gaussian_is_exact_without_harmonic_amplitude",
    "finite_density_coefficient_differs_from_finite_move_ratio",
    "density_alone_does_not_determine_signed_amplitude_energy",
    "complex_action_equation_is_schrodinger_equation_1d_and_3d",
    "complex_action_equation_splits_into_changed_pair_1d_and_3d",
    "complex_action_gradient_square_is_bilinear_not_hermitian",
    "nonvanishing_wave_need_not_have_single_valued_action",
]


def run() -> dict:
    x, t, xs, theta = sp.symbols("x t x_s theta", real=True)
    h, m, s, p = sp.symbols("hbar m sigma p", positive=True)
    results: list[dict] = []

    def record(name: str, ok: bool, detail: str) -> None:
        results.append({"check": name, "passed": bool(ok), "detail": detail})

    def zero(expr) -> bool:
        return sp.simplify(sp.expand(expr)) == 0

    rho0 = sp.exp(-x**2 / (2 * s**2)) / (s * sp.sqrt(2 * sp.pi))
    amp = (2 * sp.pi * s**2) ** sp.Rational(-1, 4) * sp.exp(-x**2 / (4 * s**2))
    total = sp.integrate(rho0, (x, -sp.oo, sp.oo))
    record("normalised_density_has_integral_one", total == 1 and zero(amp**2 - rho0),
           f"integral of rho_0 over the line = {total}; a^2 = rho_0")

    raw = sp.integrate(sp.exp(-x**2 / (2 * s**2)), (x, -sp.oo, sp.oo))
    record("unnormalised_density_does_not_have_integral_one",
           zero(raw - s * sp.sqrt(2 * sp.pi)) and raw.subs(s, 1) != 1,
           f"integral of exp(-x^2/(2 sigma^2)) = {raw}; at sigma = 1 it is {raw.subs(s, 1)}")

    def residuals(a, phi):
        psi = a * sp.exp(sp.I * phi / h)
        hj = sp.diff(phi, t) + sp.diff(phi, x) ** 2 / (2 * m)
        cont = sp.diff(a**2, t) + sp.diff(a**2 * sp.diff(phi, x), x) / m
        sch = sp.I * h * sp.diff(psi, t) + h**2 / (2 * m) * sp.diff(psi, x, 2)
        return psi, hj, cont, sch

    for name, mom in (("at_rest", sp.Integer(0)), ("fixed_momentum", p)):
        a = amp.subs(x, x - mom * t / m)
        phi = mom * x - mom**2 / (2 * m) * t
        psi, hj, cont, sch = residuals(a, phi)
        u = x - mom * t / m
        closed = h**2 / (8 * m * s**4) * (u**2 - 2 * s**2) * psi
        at_centre = sp.simplify((sch / psi).subs(x, mom * t / m))
        record(f"normalised_gaussian_{name}_classical_equations", zero(hj) and zero(cont),
               f"Hamilton-Jacobi residual = {sp.simplify(hj)}, continuity residual = {sp.simplify(cont)}")
        record(f"normalised_gaussian_{name}_schrodinger_residual",
               zero((sch - closed) / psi) and zero(at_centre + h**2 / (4 * m * s**2)) and not zero(sch / psi),
               "S[psi] = hbar^2/(8 m sigma^4) ((x - p t/m)^2 - 2 sigma^2) psi; "
               f"S[psi]/psi at the centre = {at_centre}, not zero")
        path = xs + mom * t / m
        on_path = zero(m * sp.diff(path, t) - sp.diff(phi, x).subs(x, path))
        rho_26 = rho0.subs(x, xs) * sp.exp(-sp.integrate(
            (sp.diff(phi, x, 2) / m).subs(x, path).subs(t, theta), (theta, 0, t)))
        record(f"normalised_gaussian_{name}_density_is_path_integral_2_6",
               on_path and zero(rho_26 - (a**2).subs(x, path)),
               "paths x(t) = x_s + p t/m solve m dx/dt = d phi/dx; (2.6) keeps rho_0(x_s) on each path")

    q = 1 + sp.I * h * t / (2 * m * s**2)
    psi_true = (2 * sp.pi * s**2) ** sp.Rational(-1, 4) * q ** sp.Rational(-1, 2) * sp.exp(-x**2 / (4 * s**2 * q))
    sch_true = sp.I * h * sp.diff(psi_true, t) + h**2 / (2 * m) * sp.diff(psi_true, x, 2)
    record("spreading_solution_solves_schrodinger_from_the_same_wave",
           zero(sch_true / psi_true) and zero(psi_true.subs(t, 0) - amp),
           "psi_t solves i hbar psi_t' + hbar^2/(2m) psi_t'' = 0 and equals a at t = 0")

    spread = 1 + h**2 * t**2 / (4 * m**2 * s**4)
    width = s**2 * spread
    dens_closed = sp.exp(-x**2 / (2 * width)) / sp.sqrt(2 * sp.pi * width)
    dens_true = psi_true * sp.conjugate(psi_true)

    def same_everywhere(candidate) -> bool:
        return sp.simplify(sp.expand_complex(dens_true - candidate)) == 0

    # Second route, branch by branch: |q^(-1/2)|^2 = (1 + tau^2)^(-1/2) and
    # 2 Re(-x^2 / (4 sigma^2 q)) = -x^2 / (2 width), with tau = hbar t / (2 m sigma^2) real.
    modulus_ok = zero(sp.Abs(q ** sp.Rational(-1, 2)) ** 2 - 1 / sp.sqrt(spread))
    exponent_ok = zero(2 * sp.re(-x**2 / (4 * s**2 * q)) + x**2 / (2 * width))
    global_ok = same_everywhere(dens_closed)
    record("spreading_density_equals_closed_form_for_all_x_and_t",
           global_ok and modulus_ok and exponent_ok,
           "psi_t conj(psi_t) - closed form simplifies to 0 for real x, t and positive hbar, m, sigma; "
           f"modulus of the prefactor: {modulus_ok}; real part of the exponent: {exponent_ok}")

    samples = [{x: sp.Rational(1, 3), t: sp.Rational(2, 5), h: 1, m: 1, s: 1},
               {x: sp.Rational(-7, 4), t: 3, h: 2, m: sp.Rational(1, 2), s: sp.Rational(3, 2)}]

    def same_at_samples(candidate) -> bool:
        return all(sp.simplify(sp.expand_complex(dens_true.subs(v) - candidate.subs(v))) == 0 for v in samples)

    wrong = dens_closed * (1 + (x - sp.Rational(1, 3)) * (x + sp.Rational(7, 4)))
    record("sample_points_agree_and_do_not_replace_the_proof",
           same_at_samples(dens_closed) and same_at_samples(wrong) and not same_everywhere(wrong),
           "the closed form agrees at two exact rational points; a wrong density built to agree at "
           "both points passes the sample comparison and is refused by the symbolic equality")

    norm_t = sp.simplify(sp.integrate(dens_closed, (x, -sp.oo, sp.oo)))
    peak = sp.simplify(dens_closed.subs(x, 0))
    peak_closed = 1 / (sp.sqrt(2 * sp.pi) * s * sp.sqrt(spread))
    record("spreading_density_has_integral_one_and_decaying_peak",
           global_ok and norm_t == 1 and zero(peak - peak_closed)
           and zero(sp.Abs(psi_true.subs(x, 0)) ** 2 - peak_closed),
           f"integral over the line of the proved density = {norm_t} at every t; "
           f"|psi_t(0)|^2 = {peak}; the constructed wave keeps 1/(sigma sqrt(2 pi))")

    u, v, big = sp.symbols("u v R", real=True)
    affine = sp.integrate((u * x + v) ** 2, (x, -big, big))
    record("affine_amplitude_has_unbounded_square_integral",
           zero(affine - 2 * big * (big**2 * u**2 + 3 * v**2) / 3)
           and zero(sp.diff(u * x + v, x, 2)),
           f"integral of (u x + v)^2 over [-R, R] = {sp.factor(affine)}; "
           "its coefficients of R^3 and R are 2 u^2/3 and 2 v^2, both nonnegative, zero only for u = v = 0")

    omega = sp.symbols("omega", positive=True)
    ground_a = sp.exp(-m * omega * x**2 / (2 * h))
    ground_phi = -h * omega * t / 2
    ground_v = m * omega**2 * x**2 / 2
    ground_wave = ground_a * sp.exp(sp.I * ground_phi / h)
    ground_h = sp.diff(ground_phi, t) + sp.diff(ground_phi, x)**2 / (2 * m) + ground_v
    ground_c = sp.diff(ground_a**2, t) + sp.diff(ground_a**2 * sp.diff(ground_phi, x) / m, x)
    ground_q = -h**2 * sp.diff(ground_a, x, 2) / (2 * m * ground_a)
    ground_s = sp.I * h * sp.diff(ground_wave, t) + h**2 * sp.diff(ground_wave, x, 2) / (2 * m) - ground_v * ground_wave
    record("stationary_gaussian_is_exact_without_harmonic_amplitude",
           zero(ground_c) and zero(ground_s) and zero(ground_h + ground_q)
           and zero(ground_h - (ground_v - h * omega / 2))
           and zero(sp.diff(ground_a, x, 2) / ground_a - (m**2 * omega**2 * x**2 / h**2 - m * omega / h))
           and sp.simplify(sp.diff(ground_a, x, 2).subs(x, 0)).is_negative is True,
           "oscillator ground state: S=C=H+Q=0, H=V-hbar omega/2; a_xx(0)=-m omega/hbar < 0")
    center, step = sp.symbols("center step")
    local_energy = (center - 1)**2 + (1 - center)**2
    energy_move = sp.expand(local_energy.subs(center, center + step) - local_energy)
    density_move = sp.expand((center + step)**2 - center**2)
    ratio = energy_move.coeff(step, 1) / density_move.coeff(step, 1)
    finite_ratio = (energy_move / density_move).subs({center: 2, step: 1})
    record("finite_density_coefficient_differs_from_finite_move_ratio",
           ratio.subs(center, 2) == 1 and finite_ratio == sp.Rational(6, 5),
           "neighbors 1,1; center 2; move 1: coefficient ratio 1, finite increment ratio 6/5")
    record("density_alone_does_not_determine_signed_amplitude_energy",
           local_energy.subs(center, 1) == 0 and local_energy.subs(center, -1) == 8
           and (center**2).subs(center, 1) == (center**2).subs(center, -1),
           "neighbors 1,1; centers +1 and -1 have density 1 but energies 0 and 8")

    # The equation of the follow-up arXiv:2609.14480 (its eq. 5, no vector potential, flat metric):
    # K[W] = W_t + (grad W . grad W)/(2m) + V - (i hbar/2m) Lap W, for psi = exp(i W/hbar), W complex.
    # grad W . grad W = sum_j (d_j W)^2 is the complex bilinear square: no conjugation is taken.
    # The source writes it with a transpose. A conjugated (Hermitian) square is a different equation;
    # the check complex_action_gradient_square_is_bilinear_not_hermitian is the control against it.
    yy, zz = sp.symbols("y z", real=True)

    def complex_action_checks(coords):
        w_fn = sp.Function("W")(*coords, t)
        v_fn = sp.Function("V", real=True)(*coords, t)
        lap = lambda f: sum(sp.diff(f, c, 2) for c in coords)
        grad2 = lambda f: sum(sp.diff(f, c) ** 2 for c in coords)
        k_of = lambda w: sp.diff(w, t) + grad2(w) / (2 * m) + v_fn - sp.I * h * lap(w) / (2 * m)
        wave = sp.exp(sp.I * w_fn / h)
        s_wave = sp.I * h * sp.diff(wave, t) + h**2 * lap(wave) / (2 * m) - v_fn * wave
        identity = zero(sp.expand(s_wave / wave + k_of(w_fn)))
        # Negative control: without the second-derivative term the identity fails.
        control = not zero(sp.expand(s_wave / wave + k_of(w_fn) + sp.I * h * lap(w_fn) / (2 * m)))
        phase = sp.Function("phi", real=True)(*coords, t)
        amp = sp.Function("a", positive=True)(*coords, t)
        h_res = sp.diff(phase, t) + grad2(phase) / (2 * m) + v_fn
        q_pot = -h**2 * lap(amp) / (2 * m * amp)
        c_res = sp.diff(amp**2, t) + sum(sp.diff(amp**2 * sp.diff(phase, c) / m, c) for c in coords)
        split = zero(sp.expand(k_of(phase - sp.I * h * sp.log(amp)) - ((h_res + q_pot) - sp.I * h * c_res / (2 * amp**2))))
        log_amp = sp.log(amp)
        q_parts = zero(sp.expand(q_pot + h**2 * (lap(log_amp) + grad2(log_amp)) / (2 * m)))
        return identity, control, split and q_parts

    one_d = complex_action_checks((x,))
    three_d = complex_action_checks((x, yy, zz))
    record("complex_action_equation_is_schrodinger_equation_1d_and_3d",
           one_d[0] and one_d[1] and three_d[0] and three_d[1],
           "for psi = exp(i W/hbar), W complex: S[psi] = -K[W] psi with "
           "K[W] = W_t + (grad W . grad W)/(2m) + V - (i hbar/2m) Lap W, where grad W . grad W = sum_j (d_j W)^2 "
           "is complex bilinear (no conjugation); without the last term the identity fails")
    record("complex_action_equation_splits_into_changed_pair_1d_and_3d",
           one_d[2] and three_d[2],
           "with W = phi - i hbar ln a, phi real, a > 0: K[W] = (H + Q) - i hbar C/(2 a^2), "
           "so K[W] = 0 exactly when H + Q = 0 and C = 0; "
           "and Q = -(hbar^2/2m)(Lap ln a + |grad ln a|^2), ln a real")

    # Control for the convention: the oscillator ground state written as one complex action.
    osc_w = -h * omega * t / 2 + sp.I * m * omega * x**2 / 2
    osc_v = m * omega**2 * x**2 / 2
    osc_wave = sp.exp(sp.I * osc_w / h)
    osc_s = sp.I * h * sp.diff(osc_wave, t) + h**2 * sp.diff(osc_wave, x, 2) / (2 * m) - osc_v * osc_wave
    osc_rest = sp.diff(osc_w, t) + osc_v - sp.I * h * sp.diff(osc_w, x, 2) / (2 * m)
    osc_k_bilinear = osc_rest + sp.diff(osc_w, x) ** 2 / (2 * m)
    osc_k_hermitian = osc_rest + sp.conjugate(sp.diff(osc_w, x)) * sp.diff(osc_w, x) / (2 * m)
    record("complex_action_gradient_square_is_bilinear_not_hermitian",
           zero(osc_wave - ground_wave) and zero(osc_s / osc_wave) and zero(osc_k_bilinear)
           and zero(osc_k_hermitian - m * omega**2 * x**2)
           and not zero(osc_s / osc_wave + osc_k_hermitian),
           "W = -hbar omega t/2 + i m omega x^2/2, V = m omega^2 x^2/2: S[psi] = 0 and K[W] = 0 with (W_x)^2; "
           "with conj(W_x) W_x the same expression equals m omega^2 x^2, so S[psi] = -K[W] psi fails for it")

    # Scope of the converse: psi != 0 gives a logarithm locally, not a single-valued one on every domain.
    vortex = x + sp.I * yy
    vortex_s = (sp.I * h * sp.diff(vortex, t)
                + h**2 * (sp.diff(vortex, x, 2) + sp.diff(vortex, yy, 2) + sp.diff(vortex, zz, 2)) / (2 * m))
    on_circle = vortex.subs({x: sp.cos(theta), yy: sp.sin(theta)})
    winding = sp.integrate(sp.simplify(sp.diff(on_circle, theta) / on_circle), (theta, 0, 2 * sp.pi))
    record("nonvanishing_wave_need_not_have_single_valued_action",
           zero(vortex_s) and zero(sp.Abs(on_circle) ** 2 - 1) and zero(winding - 2 * sp.pi * sp.I),
           "psi = x + i y with V = 0, off the axis x = y = 0: S[psi] = 0, psi != 0, and the integral of "
           "d psi/psi around the unit circle about the axis is 2 pi i; a single-valued W with "
           "psi = exp(i W/hbar) would give 0")

    names = [r["check"] for r in results]
    passed = all(r["passed"] for r in results) and names == EXPECTED_CHECKS
    return {"authority_effect": "None", "passed": passed, "assertion_set_matches": names == EXPECTED_CHECKS,
            "checks": results}


def own_digest() -> str:
    # Line endings are normalised to LF first, so a checkout with CRLF gives the same digest.
    return hashlib.sha256(Path(__file__).resolve().read_bytes().replace(b"\r\n", b"\n")).hexdigest()


# Fields that record the environment of the recorded run. They are not reproducible on another
# machine, so --check-receipt requires them to be strings and reports them; it does not compare them.
UNVERIFIED_METADATA = ("python", "sympy")


def receipt_for(report: dict, digest: str) -> dict:
    return {
        "authority_effect": "None",
        "script": SCRIPT_NAME,
        "script_sha256": digest,
        "script_sha256_note": "SHA-256 of the script bytes with CRLF replaced by LF",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "unverified_metadata": list(UNVERIFIED_METADATA),
        "assertion_set": EXPECTED_CHECKS,
        "passed": report["passed"],
        "checks": report["checks"],
        "scope": "One run of this script on the bytes named by script_sha256. It binds the script and "
                 "its output; it binds no Lean file and no other record, and it promotes no status.",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write-receipt", metavar="PATH", help="run, then write the receipt")
    group.add_argument("--check-receipt", metavar="PATH", help="run, then compare with a committed receipt")
    args = parser.parse_args()

    before = own_digest()
    report = run()
    after = own_digest()
    if before != after:
        print(json.dumps({"refused": "SourceChangedDuringRun", "before": before, "after": after}))
        return 2

    if args.check_receipt:
        problems = []
        environment = {}
        try:
            recorded = json.loads(Path(args.check_receipt).read_text(encoding="utf-8"))
        except (OSError, ValueError) as error:
            recorded, problems = {}, [f"receipt unreadable: {error}"]
        if not isinstance(recorded, dict):
            problems.append("receipt must be a JSON object")
        else:
            expected = receipt_for(report, before)
            for field in sorted(set(recorded) - set(expected)):
                problems.append(f"receipt has an unexpected field: {field}")
            for field in expected:
                if field not in recorded:
                    problems.append(f"receipt field missing: {field}")
                elif field in UNVERIFIED_METADATA:
                    if not isinstance(recorded[field], str) or not recorded[field]:
                        problems.append(f"receipt field must be a non-empty string: {field}")
                    elif recorded[field] != expected[field]:
                        environment[field] = {"recorded": recorded[field], "this_run": expected[field]}
                # Canonical JSON distinguishes booleans from integers.
                elif json.dumps(recorded[field], sort_keys=True) != json.dumps(expected[field], sort_keys=True):
                    problems.append(f"receipt field differs: {field}")
        if report.get("passed") is not True or report.get("assertion_set_matches") is not True:
            problems.append("a fresh check does not pass")
        result = {"current": not problems, "problems": problems}
        if environment:
            result["unverified_metadata_differs"] = environment
        print(json.dumps(result))
        return 0 if not problems else 1

    print(json.dumps(report, indent=1))
    if not report["passed"]:
        return 1
    if args.write_receipt:
        text = json.dumps(receipt_for(report, before), indent=1, ensure_ascii=False) + "\n"
        with open(args.write_receipt, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Independent negative controls for the PR-204 numerical claim repairs.

AuthorityEffect: None. These exercise pure diagnostic functions, never receipt
writers. Numerical agreement is not a continuum theorem or a certificate.
"""

from __future__ import annotations

import cmath
import hashlib
import importlib.util
import json
import math
import subprocess
import shutil
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))


def _load(filename):
    path = ROOT / "experiments" / filename
    name = "_review_" + path.stem
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def arithmetic():
    return _load("exp_c046_path_a_arith.py")


def test_interval_widths_do_not_supply_a_missing_matrix_or_eigenvalue(arithmetic):
    receipt = arithmetic.validate_all_stages()
    assert receipt["reviewed_status"] == "NOT_CERTIFIED"
    assert receipt["all_stages_validated"] is False
    assert receipt["certificate_authority"] is False
    assert receipt["lambda_min_numerical"] is None
    assert receipt["certified_lambda_min_lower_bound"] is None
    stages = {row["stage"]: row for row in receipt["stages"]}
    assert set(stages) == {"poles", "F", "arch", "assembly", "eigensign"}
    assert all(not row["validated"] and row["missing"] for row in stages.values())
    assert receipt["stages_covered"] == len(stages)


def test_pole_intervals_enclose_independently_evaluated_formula(arithmetic):
    import mpmath as mp

    receipt = arithmetic.validate_all_stages()
    d = receipt["d"]
    assert len(receipt["pole_formula_intervals"]) == d * (d + 1) // 2
    with mp.workdps(60):
        h = mp.log(receipt["N"]) / (2 * (receipt["M"] + 4))
        centers = [(k + 2) * h for k in range(d)]
        for row in receipt["pole_formula_intervals"]:
            transform = sum(
                b * 2 * h * mp.cosh(c / 2) * (mp.sinh(h / 4) / (h / 4))**4
                for b, c in zip(row["b"], centers)
            )
            value = 2 * transform**2
            assert mp.mpf(row["lower"]) <= value <= mp.mpf(row["upper"])
        for row in receipt["float_log_diagnostics"]:
            error = abs(mp.mpf(math.log(row["n"])) - mp.log(row["n"]))
            assert error <= mp.mpf(row["float_log_error_upper"])


def test_sinhc_removable_point_is_not_an_interval_crossing_bound(arithmetic):
    assert arithmetic.iv_sinhc4(arithmetic.iv.mpf(0)) == 1
    with pytest.raises(ValueError, match="crossing zero"):
        arithmetic.iv_sinhc4(arithmetic.iv.mpf([-0.1, 0.1]))


def test_even_positive_type_does_not_force_an_entire_even_square():
    receipt = _load("exp_c049_boas_kac_bridge.py").evaluate_boas_kac_factorization_checks()
    counter = receipt["counterexample"]
    eps, u = Fraction(counter["eps"]), Fraction(counter["u"])
    assert float(8 * eps + u) == counter["F_support_half_width"] < math.log(5)
    # Algebraic roots of 2*w^2+5*w+2 are distinct and nonzero. Hence
    # 5+4*cos(u*z) has a simple nonreal zero at exp(i*u*z)=-1/2.
    for root in (Fraction(-1, 2), Fraction(-2)):
        assert 2 * root**2 + 5 * root + 2 == 0
        assert 4 * root + 5 != 0
    z = complex(math.pi, math.log(2)) / float(u)
    sinc = cmath.sin(float(eps) * z) / (float(eps) * z)
    residual = abs(5 + 4 * cmath.cos(float(u) * z))
    derivative = abs(sinc**8 * (-4 * float(u) * cmath.sin(float(u) * z)))
    assert residual < 1e-12 and derivative > 0.1
    assert counter["numerical_zero_residual"] == pytest.approx(residual)
    assert counter["numerical_derivative_magnitude"] == pytest.approx(derivative)
    assert receipt["reviewed_status"] == "REAL_EVEN_FACTOR_CLAIM_REFUTED"
    assert receipt["bridge_status"] == "OPEN"
    assert receipt["certificate_authority"] is False
    assert counter["numerical_checks_are_not_the_proof"] is True
    # The retained triangular fixture can factor without repairing the general claim.
    for row in receipt["retained_special_case_checks"]:
        assert row["hat_F"] == pytest.approx(2 * (math.sin(row["t"]) / row["t"])**2)
        assert row["abs_err"] < 1e-12


@pytest.fixture(scope="module")
def finite_zero_diagnostic():
    return _load("exp_c050_infimum_extremal.py").compute_infimum_extremal_evidence()


def test_small_truncated_zero_sum_does_not_certify_a_uniform_tail(finite_zero_diagnostic):
    receipt = finite_zero_diagnostic
    assert receipt["omitted_zero_tail_bound"] is None
    assert receipt["infimum_verdict"] == receipt["continuum_infimum_status"] == "OPEN"
    assert receipt["g4_g5_status_after"] == "NOT_RESOLVED"
    assert receipt["concentration_diagnostic"]["certified_continuum_bound"] is None
    assert receipt["certificate_authority"] is False


def test_truncated_zero_witnesses_replay_from_exported_coefficients(finite_zero_diagnostic):
    receipt = finite_zero_diagnostic
    zeros = np.asarray(receipt["zero_ordinates_float_inputs"])
    assert len(zeros) == 30
    xs = np.linspace(0, receipt["L_g"], receipt["grid_points"])
    # Independent trapezoidal assembly, including both half-weight endpoints.
    basis = np.array([
        (1 - (xs / receipt["L_g"])**2)**3 * np.cos(m * math.pi * xs / receipt["L_g"])
        for m in range(receipt["basis_dimension"])
    ])
    assert len(receipt["witness_trials"]) == 7
    for row in receipt["witness_trials"]:
        coefficients = np.asarray(row["coefficients"])
        assert len(coefficients) == len(basis)
        values = coefficients @ basis
        norm_squared = 2 * np.trapezoid(values**2, xs)
        amplitudes = np.array([2 * np.trapezoid(values * np.cos(gamma * xs), xs) for gamma in zeros])
        assert norm_squared == pytest.approx(row["discrete_L2_norm_squared"], abs=1e-12)
        assert norm_squared == pytest.approx(1, abs=1e-12)
        assert amplitudes == pytest.approx(row["sampled_fourier_values"], abs=1e-12)
        assert row["truncated_30_zero_sum"] == pytest.approx(2 * float(amplitudes @ amplitudes), abs=1e-15)
        assert row["truncated_30_zero_sum"] >= 0
        canceled = row["requested_cancellations"]
        if canceled:
            assert max(abs(amplitudes[:canceled])) < 1e-10


@pytest.mark.parametrize("kwargs", [
    {"N": 1}, {"N": True}, {"M": -1}, {"M": 1.5},
    {"T0": 0}, {"T0": math.inf}, {"T0": math.nan},
    {"sample_points": -1}, {"sample_points": True},
])
def test_m4_majorant_rejects_invalid_domains(kwargs):
    with pytest.raises(ValueError):
        _load("exp_c045_m4_enclosure.py").compute_m4_enclosure(**kwargs)


def test_m4_enclosure_prices_the_actual_finite_interval():
    module = _load("exp_c045_m4_enclosure.py")
    low = module.compute_m4_enclosure(N=5, M=0, T0=1)
    high = module.compute_m4_enclosure(N=5, M=0, T0=200)
    assert high["psi_majorant_upper"] > low["psi_majorant_upper"]
    assert high["max_m4_enclosure"] > low["max_m4_enclosure"] > 0
    assert high["certificate_authority"] is False
    assert high["reviewed_status"] == "CONDITIONAL_INTERVAL_M4_BOUND"
    assert high["sample_status"] == "NOT_RUN"
    assert all(row["m4_sampled"] is None for row in high["directions"])


@pytest.fixture(scope="module")
def hs():
    from src import interval_hs_enclosure
    return interval_hs_enclosure


@pytest.mark.parametrize("N,base", [(5, 5), (16, 2), (32, 2), (64, 2)])
def test_exact_integer_cutoff_keeps_the_last_prime_power(hs, N, base):
    import mpmath as mp

    receipt = hs.compute_hs_interval_enclosure_for_N(1.0, N, steps=32)
    assert receipt["arithmetic_cutoff"] == receipt["N"] == N
    with mp.workdps(60):
        exact_sum = mp.fsum(
            mp.log(p) / mp.sqrt(p**k)
            for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
            for k in range(1, 7) if p**k <= N
        )
        assert mp.mpf(receipt["S_lower"]) <= exact_sum <= mp.mpf(receipt["S_upper"])
        last = hs.mangoldt_sum_interval(N) - hs.mangoldt_sum_interval(N - 1)
        assert mp.mpf(float(last.a)) <= mp.log(base) / mp.sqrt(N) + mp.mpf("1e-16")
        assert mp.mpf(float(last.b)) >= mp.log(base) / mp.sqrt(N) - mp.mpf("1e-16")
        assert mp.mpf(receipt["L_lower"]) <= mp.log(N) <= mp.mpf(receipt["L_upper"])


def test_hs_constants_match_the_declared_normalized_fourier_norm(hs):
    import mpmath as mp

    receipt = hs.compute_hs_interval_enclosure_for_N(1.0, 5, steps=64)
    with mp.workdps(60):
        kappa = 1 / mp.sqrt(2)
        assert mp.mpf(receipt["kappa_s_lower"]) <= kappa <= mp.mpf(receipt["kappa_s_upper"])
        # Independent smooth quadrature is a numerical cross-check, not the
        # proof of enclosure. The conservative interval covers its value.
        J = mp.sqrt(mp.quad(lambda t: (mp.log(t + 2) + 6)**2 / (1 + t*t), [0, 1, 20, mp.inf]))
        assert receipt["J_s_lower"] < J < receipt["J_s_upper"]
        assert receipt["arch_coefficient_lower"] < J / mp.sqrt(mp.pi) < receipt["arch_coefficient_upper"]
    assert receipt["certificate_authority"] is False
    assert "1/(2*pi)" in receipt["norm_definition"]


def test_float_support_is_not_silently_reinterpreted_as_symbolic_log_N(hs):
    import mpmath as mp

    support = math.log(5)
    receipt = hs.compute_hs_interval_enclosure(1.0, support, steps=32)
    with mp.workdps(60):
        actual_cutoff = int(mp.floor(mp.exp(mp.mpf(support))))
    assert receipt["arithmetic_cutoff"] == actual_cutoff
    exact = hs.compute_hs_interval_enclosure_for_N(1.0, 5, steps=32)
    assert exact["arithmetic_cutoff"] == 5
    assert receipt["support_semantics"] != exact["support_semantics"]
    with pytest.raises(ValueError, match="point-float S"):
        hs.compute_hs_interval_enclosure(1.0, support, S_val=0, steps=32)


@pytest.mark.parametrize("s", [0.5, 0.0, -1.0, math.nan, math.inf])
def test_hs_interval_refuses_outside_integrability_domain(hs, s):
    with pytest.raises(ValueError, match="greater than 1/2"):
        hs.compute_hs_interval_enclosure_for_N(s, 5, steps=32)


@pytest.mark.parametrize("steps", [0, -1, 1.5, True])
def test_hs_interval_refuses_invalid_partition(hs, steps):
    with pytest.raises(ValueError, match="positive integer"):
        hs.compute_hs_interval_enclosure_for_N(1.0, 5, steps=steps)


@pytest.mark.parametrize("N", [1, 0, True, 5.0, 100001])
def test_hs_interval_refuses_invalid_or_out_of_bound_integer_cutoff(hs, N):
    with pytest.raises(ValueError):
        hs.compute_hs_interval_enclosure_for_N(1.0, N, steps=32)


@pytest.mark.parametrize("L", [0, -1, math.nan, math.inf, 20.0])
def test_hs_interval_refuses_invalid_or_out_of_bound_support(hs, L):
    with pytest.raises(ValueError):
        hs.compute_hs_interval_enclosure(1.0, L, steps=32)


def test_hs_table_census_is_complete_without_recomputing_the_full_table(hs, monkeypatch):
    monkeypatch.setattr(hs, "compute_hs_interval_enclosure_for_N", lambda s, N, steps: (s, N, steps))
    table = hs.generate_enclosure_table(steps=32)
    assert table == [(s, N, 32) for N in (5, 16, 32, 64) for s in (0.6, 0.75, 1.0, 1.25, 1.5, 2.0, 2.4)]


def test_interval_utility_has_no_ungated_numeric_cli():
    proc = subprocess.run(
        [sys.executable, str(ROOT / "src" / "interval_hs_enclosure.py")],
        capture_output=True, text=True, timeout=30,
    )
    assert proc.returncode != 0
    assert "REFUSED:" in proc.stderr
    assert "rh_execute.py" in proc.stderr


def test_ladder_replays_actual_stored_matrices_without_issuing_certificates():
    receipt = _load("exp_c051_cert_ladder.py").compute_cert_ladder()
    assert receipt["all_rungs_certified_psd"] is False
    assert receipt["certificate_authority"] is False
    assert {rung["N"] for rung in receipt["rungs"]} == {16, 32, 64}
    for rung in receipt["rungs"]:
        raw = (ROOT / rung["historical_input"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == rung["historical_input_sha256"]
        value = json.loads(raw)
        for component in rung["historical_matrix_key"].split("."):
            value = value[component]
        eigenvalue = float(np.linalg.eigvalsh(np.array(value))[0])
        assert rung["recomputed_float_eigenvalue"] == eigenvalue
        assert rung["absolute_replay_difference"] == abs(rung["recorded_float_eigenvalue"] - eigenvalue)
        assert rung["matrix_entries_recomputed"] is False
        assert rung["certified_lambda_min_lower_bound"] is None
        assert rung["is_positive_definite"] is None


@pytest.fixture
def ladder_fixture(tmp_path, monkeypatch):
    module = _load("exp_c051_cert_ladder.py")
    directory = tmp_path / "experiments"
    directory.mkdir()
    for filename in (
        "exp_c024_simpson_g16_assembly_result.json",
        "exp_c025_simpson_g32_cert_result.json",
        "exp_c026_simpson_g64_cert_result.json",
    ):
        shutil.copy2(ROOT / "experiments" / filename, directory / filename)
    monkeypatch.setattr(module, "ROOT", tmp_path)
    return module, directory / "exp_c024_simpson_g16_assembly_result.json"


@pytest.mark.parametrize("defect", ["configuration", "panels", "shape", "asymmetric", "nonfinite_matrix", "nonfinite_eigenvalue"])
def test_ladder_refuses_malformed_historical_inputs(ladder_fixture, defect):
    module, path = ladder_fixture
    blob = json.loads(path.read_text(encoding="utf-8"))
    assemblies = blob["result"]["assemblies"]
    assembly = assemblies[max(assemblies, key=int)]
    if defect == "configuration":
        blob["N"] = 17
    elif defect == "panels":
        assembly["n_t"] += 1
    elif defect == "shape":
        assembly["G"] = [[1]]
    elif defect == "asymmetric":
        assembly["G"][0][1] += 1
    elif defect == "nonfinite_matrix":
        assembly["G"][0][0] = math.nan
    else:
        assembly["lambda_min"] = math.inf
    path.write_text(json.dumps(blob), encoding="utf-8")
    with pytest.raises(ValueError, match="historical"):
        module.compute_cert_ladder()


def test_negative_matrix_cannot_inherit_a_positive_historical_eigenvalue(ladder_fixture):
    module, path = ladder_fixture
    blob = json.loads(path.read_text(encoding="utf-8"))
    assemblies = blob["result"]["assemblies"]
    assembly = assemblies[max(assemblies, key=int)]
    assembly["G"] = np.diag([-1.0, 1.0, 2.0, 3.0]).tolist()
    assembly["lambda_min"] = 0.25
    path.write_text(json.dumps(blob), encoding="utf-8")
    rung = module.compute_cert_ladder()["rungs"][0]
    assert rung["recorded_float_eigenvalue"] == 0.25
    assert rung["recomputed_float_eigenvalue"] == -1
    assert rung["absolute_replay_difference"] == 1.25
    assert rung["certified_lambda_min_lower_bound"] is None
    assert rung["is_positive_definite"] is None


def _cubic_second_derivative(u):
    """Independent derivative of the two displayed cubic polynomial pieces."""
    a = abs(u)
    if a < 1:
        return -2 + 3 * a
    return 2 - a if a < 2 else 0


@pytest.mark.parametrize("level", [0, 1, 2])
def test_cardinal_neighbor_mode_breaks_the_restricted_origin_jet_lock(level):
    from src.bspline_basis import EvenCardinalCubicBasis

    basis = EvenCardinalCubicBasis(L=math.log(5) / 2, j=level)
    h = basis.h
    value = basis.psi(1, 0)
    assert value == pytest.approx(1 / 3)
    second = (_cubic_second_derivative(-1) + _cubic_second_derivative(1)) / h**2
    assert second == 2 / h**2
    assert second / value == pytest.approx(6 / h**2)
    assert second / value != pytest.approx(-3 / h**2)
    delta = h * 1e-4
    finite_difference = (basis.psi(1, delta) - 2 * value + basis.psi(1, -delta)) / delta**2
    assert finite_difference == pytest.approx(second, rel=1e-3)
    # This single admissible basis generator refutes transporting the negative
    # ratio identity to the full cardinal carrier; it does not prove density.


@pytest.mark.parametrize("M", [0, 2, 8, 16])
def test_margin_basis_misses_a_second_jet_even_when_target_value_is_zero(M):
    module = _load("exp_c029_spline_density_witness.py")
    L = math.log(5) / 2
    basis = module.EvenCubicBSplineBasis(L=L, M=M)
    assert basis.mode == "margin"
    for k, center in enumerate(basis.centers):
        assert center >= 2 * basis.h
        assert basis.psi(k, 0) == 0
        assert _cubic_second_derivative(center / basis.h) / basis.h**2 == 0
    assert module.g_star_vanish0(0, L) == 0
    # x^2*(L^2-x^2)^3 = L^6*x^2 + O(x^4), so its second jet is 2L^6.
    target_second = 2 * L**6
    assert target_second > 0
    delta = L * 1e-5
    numeric_second = (module.g_star_vanish0(delta, L) + module.g_star_vanish0(-delta, L)) / delta**2
    assert numeric_second == pytest.approx(target_second, rel=1e-8)
    # Every finite linear combination has zero second jet at zero, leaving
    # at least 2L^6 error in the C2 derivative seminorm at this fixed point.


def test_c042_current_writer_uses_normalized_exact_N_enclosures():
    module = _load("exp_c042_hs_continuity_constants.py")
    receipt = module.compute_hs_continuity_constants(steps=8)
    assert receipt["reviewed_status"] == "CONDITIONAL_INTERVAL_CONTINUITY_BOUND"
    assert receipt["certificate_authority"] is False
    assert "1/(2*pi)" in receipt["norm_definition"]
    assert "J_s/sqrt(pi)" in receipt["claim"]
    rows = receipt["rows"]
    assert {(row["N"], row["s"]) for row in rows} == {
        (N, s) for N in (5, 16, 32, 64) for s in (0.51, 0.6, 0.75, 1.0, 1.25, 1.5, 2.0, 2.4)
    }
    assert len(rows) == 32
    for row in rows:
        assert row["arithmetic_cutoff"] == row["N"]
        assert row["steps"] == 8
        assert row["C_s_lower"] <= row["C_s_upper"]
        if row["s"] == 1:
            assert row["kappa_s_lower"] <= 1 / math.sqrt(2) <= row["kappa_s_upper"]
    assert module.kappa_s(1) == pytest.approx(1 / math.sqrt(2), abs=1e-15)
    assert module.j_s(1, steps=8) == next(row["J_s_upper"] for row in rows if row["s"] == 1)


@pytest.mark.parametrize("function", ["j_s", "kappa_s"])
@pytest.mark.parametrize("invalid", [math.nan, math.inf, -math.inf])
def test_c042_compatibility_helpers_refuse_nonfinite_inputs(function, invalid):
    module = _load("exp_c042_hs_continuity_constants.py")
    with pytest.raises(ValueError, match="finite"):
        getattr(module, function)(invalid)


def test_c048_separates_sparse_origin_margin_only_and_full_cardinal_claims():
    receipt = _load("exp_c048_hs_density.py").evaluate_hs_density()
    assert receipt["density_status"] == "OPEN"
    assert receipt["convergence_contrast"] == []  # no powers of h sold as norm errors
    sparse = receipt["steelman_clause3_evaluation"]
    cardinal = receipt["full_cardinal_origin_mode"]
    margin = receipt["margin_only_C029"]
    for row in sparse["h_ratio_checks"]:
        h = Fraction(row["h"])
        assert Fraction(row["computed_ratio"]) == -3 / h**2
    for row in cardinal["h_ratio_checks"]:
        h = Fraction(row["h"])
        assert Fraction(row["e1_0"]) == Fraction(1, 3)
        assert Fraction(row["e1_pp0"]) == 2 / h**2
        assert Fraction(row["computed_ratio"]) == 6 / h**2
        assert row["violates_sparse_origin_lock"] is True
    assert cardinal["C2_density_status"] == "PROOF_CANDIDATE_REFER_TO_EC_C2_GENERATOR_REVIEW"
    assert "sl02_origin_density.md" in cardinal["analytic_pointer"]
    assert margin["C2_density_status"] == "REFUTED_AS_STATED_FOR_G_N_ZERO_VALUE"
    assert margin["target_g0"] == margin["family_second_derivative_at_0"] == "0"
    assert margin["target_second_derivative_at_0"] == "2*L_g^6"
    assert receipt["certificate_authority"] is False


def test_small_cell_identity_belongs_to_sparse_family_not_the_cardinal_neighbor():
    from src.bspline_basis import EvenCardinalCubicBasis, EvenCubicBSplineBasis

    sparse = EvenCubicBSplineBasis(L=1, M=4, mode="origin")
    coefficients = [(-1)**k * (k + 1) for k in range(sparse.dim)]
    value = lambda x: sparse.eval_g(coefficients, x)
    assert 8 * value(sparse.h / 2) - value(sparse.h) == pytest.approx(5.5 * value(0))
    cardinal = EvenCardinalCubicBasis(L=1, j=1)
    neighbor = lambda x: cardinal.psi(1, x)
    assert 8 * neighbor(cardinal.h / 2) - neighbor(cardinal.h) != pytest.approx(5.5 * neighbor(0))

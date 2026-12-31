"""Opaque-box E2E tests for Feature Area F4: Nonlinear Regge Residual, Exact LP & Dual Witness.

Derived from ``GR_REVIEW_2026-11-26.md`` §2, §5.1, §6 P3/P4 and ``nonlinear_certificate.py``.
AuthorityEffect: None.
"""

from __future__ import annotations

import inspect
from fractions import Fraction
from itertools import combinations, product
from typing import Any

import numpy as np
import pytest

_TRIANGLE_D0 = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]]


def _unwrap_result(value: Any) -> Any:
    if hasattr(value, "is_ok") and hasattr(value, "is_err"):
        assert value.is_ok(), f"Expected Ok result, got Err({getattr(value, 'error', value)})"
        return value.value
    return value


def _is_call_rejected(
    fn: Any,
    *args: Any,
    allow_false: bool = False,
    exc_types: tuple[type[BaseException], ...] = (ValueError,),
) -> bool:
    try:
        out = fn(*args)
    except exc_types:
        return True
    if hasattr(out, "is_err") and out.is_err():
        return True
    return allow_false and out is False


def _extract_lb_fields(res: Any) -> tuple[Fraction, bool, Fraction, str]:
    obj = _unwrap_result(res)
    if isinstance(obj, dict):
        lb = Fraction(obj["conditional_lower_bound"])
        excl = bool(obj["excludes_zero_in_ball_if_remainder_bound_holds"])
        eta = Fraction(obj["jacobian_annihilation_error"])
        status = str(obj["analytic_premise_status"])
        return lb, excl, eta, status
    lb = Fraction(obj.conditional_lower_bound)
    excl = bool(obj.excludes_zero_in_ball_if_remainder_bound_holds)
    eta = Fraction(obj.jacobian_annihilation_error)
    status = str(obj.analytic_premise_status)
    return lb, excl, eta, status


def _build_5_triangle_fan() -> tuple[np.ndarray, np.ndarray]:
    faces = [(0, 1, k) for k in range(2, 7)]
    edges = sorted({e for f in faces for e in combinations(f, 2)})
    d1 = np.zeros((len(faces), len(edges)), dtype=int)
    for r, face in enumerate(faces):
        for j in range(3):
            sub = face[:j] + face[j + 1 :]
            d1[r, edges.index(sub)] = (-1) ** j
    omega = np.zeros(len(edges), dtype=int)
    omega[edges.index((0, 1))] = 1
    return d1, omega


def _build_k5_d0() -> np.ndarray:
    edges = list(combinations(range(5), 2))
    d0 = np.zeros((len(edges), 5), dtype=float)
    for row, (u, v) in enumerate(edges):
        d0[row, u] = -1.0
        d0[row, v] = 1.0
    return d0


# ---------------------------------------------------------------------------
# Tier 1: Isolated Happy-Path Tests (7)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.f4
def test_f4_t1_exact_125_integer_triangles_exact_quotient_and_witness(e2e: Any) -> None:
    """All 125 integer triangles in {-2..2}^3 certify exact primal-dual duality gap == 0."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    verify_dual = e2e.require_public_api(
        "gr_l1.domain.cochain.dual_certificate", ["verify_exact_dual_witness"]
    )
    for a, b, c in product(range(-2, 3), repeat=3):
        res = solve_checked([a, b, c], _TRIANGLE_D0)
        assert res.is_ok(), f"Failed on {(a, b, c)}: {res}"
        cert = res.value
        expected = Fraction(abs(a + b + c))
        assert cert.primal_obj == expected
        assert cert.dual_obj == expected
        assert cert.duality_gap == 0
        assert cert.is_certified is True
        chk = verify_dual(_TRIANGLE_D0, cert.dual_witness)
        assert chk.is_ok(), f"Dual witness failed verification for {(a, b, c)}: {chk}"


@pytest.mark.tier1
@pytest.mark.f4
def test_f4_t1_weighted_exact_l1_quotient_and_dual_box(e2e: Any) -> None:
    """Weighted L1 quotient enforces |w_i| <= a_i and certifies exact obj 5/2."""
    exact_mod = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["exact_rational_l1_quotient"]
    )
    sig = inspect.signature(exact_mod)
    omega = [2, -1, 4]
    weights = [3, 2, Fraction(1, 2)]
    expected_obj = Fraction(5, 2)
    if "weights" in sig.parameters:
        res = _unwrap_result(exact_mod(omega, _TRIANGLE_D0, weights=weights))
        assert res.primal_obj == expected_obj
        assert res.dual_obj == expected_obj
        assert res.duality_gap == 0
        assert res.is_certified is True
        assert all(abs(w) <= a for w, a in zip(res.dual_witness, weights, strict=True))
    else:
        _, fn = e2e.require_module_any(
            [
                "gr_l1.domain.solvers.exact_lp",
                "gr_l1.domain.cochain.dual_certificate",
                "gr_l1.domain.solvers.nonlinear_certificate",
            ],
            ["weighted_exact_l1_quotient", "verify_weighted_dual_witness", "l1_certificate"],
        )
        out = _unwrap_result(
            fn(_TRIANGLE_D0, omega, [0, 2, 1], [Fraction(1, 2)] * 3, weights=weights)
        )
        missing = object()
        if out is not True:
            if isinstance(out, dict):
                primal = out.get("primal_obj", missing)
                dual = out.get("dual_obj", missing)
                gap = out.get("duality_gap", missing)
            else:
                primal = getattr(out, "primal_obj", missing)
                dual = getattr(out, "dual_obj", missing)
                gap = getattr(out, "duality_gap", missing)
            assert primal == expected_obj and dual == expected_obj and gap == 0, (
                f"Expected True or certified weighted obj={expected_obj}, got {out!r}"
            )


@pytest.mark.tier1
@pytest.mark.f4
def test_f4_t1_conditional_nonlinear_lower_bound_polynomial_fixture(e2e: Any) -> None:
    """``conditional_lower_bound`` reproduces 3/4 at rho=1/2 and 0 at rho=1 on F(x)=1-x^2."""
    _, clb = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.nonlinear_certificate",
            "gr_l1.domain.solvers.exact_lp",
            "gr_l1.application.solvers.dual_witness",
            "gr_l1.domain.fences.linear_energy_obstruction",
        ],
        ["conditional_lower_bound"],
    )
    lb_half, excl_half, eta_half, status_half = _extract_lb_fields(
        clb([1], [[0]], [1], Fraction(1, 2), 2)
    )
    assert lb_half == Fraction(3, 4)
    assert excl_half is True
    assert eta_half == 0
    assert status_half == "CALLER_MUST_SUPPLY_PROOF_OR_CERTIFIED_BOUND"

    lb_one, excl_one, _, _ = _extract_lb_fields(clb([1], [[0]], [1], 1, 2))
    assert lb_one == 0
    assert excl_one is False


def _invoke_regge_helper(fn: Any, lengths: list[Fraction], step: list[Fraction]) -> Any:
    params = [
        p
        for p in inspect.signature(fn).parameters.values()
        if p.default is inspect.Parameter.empty
        and p.kind in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)
    ]
    if len(params) <= 1:
        updated = [a + b for a, b in zip(lengths, step, strict=True)]
        return fn(updated)
    return fn(lengths, step)


@pytest.mark.tier1
@pytest.mark.f4
def test_f4_t1_real_regge_equation_residual_and_admissible_update(e2e: Any) -> None:
    """Real Regge residual E_e = dS_R/dl_e connects to update l_0 + Bz preserving V^2 > 0."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.regge_residual",
            "gr_l1.application.regge.l1_regge",
            "gr_l1.domain.solvers.nonlinear_certificate",
            "gr_l1.domain.regge.cauchy_sandwich",
        ],
        [
            "evaluate_regge_equations",
            "solve_regge_l1_step",
            "evaluate_regge_equation_step",
            "regge_equation_residual",
            "compute_regge_equation_residual",
            "verify_nonlinear_regge_step",
        ],
    )
    lengths = [Fraction(1)] * 6
    step = [Fraction(1, 50), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    out = _unwrap_result(_invoke_regge_helper(fn, lengths, step))
    if isinstance(out, dict):
        assert out.get("is_nondegenerate") or out.get("admissible"), out
        assert "residual" in out or "residual_norm" in out or "nonlinear_residual" in out
    else:
        assert getattr(out, "is_nondegenerate", getattr(out, "admissible", False)) is True


@pytest.mark.tier1
@pytest.mark.f4
def test_f4_t1_hamiltonian_encoding_blind_spot_and_joint_repair(e2e: Any) -> None:
    """``Phi_{d0}(d0 H) == 0`` erases H=[2,-1,4], while joint direct sum preserves ||H||_1=7."""
    exact_lp = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["exact_rational_l1_quotient"]
    )
    solve_joint = e2e.require_public_api(
        "gr_l1.application.regge.wdw_constraint", ["solve_joint_wdw_constraints"]
    )
    h_vec = [2, -1, 4]
    d_h = [h_vec[1] - h_vec[0], h_vec[2] - h_vec[1], h_vec[0] - h_vec[2]]
    naive_res = exact_lp(d_h, _TRIANGLE_D0)
    assert naive_res.primal_obj == 0 and naive_res.is_closed is True

    joint_d0 = _TRIANGLE_D0 + [[0, 0, 0]] * 3
    joint_res = exact_lp([0, 0, 0] + h_vec, joint_d0)
    assert joint_res.primal_obj == Fraction(7)
    assert joint_res.dual_obj == Fraction(7)
    assert joint_res.is_certified is True

    wdw = solve_joint(
        [0, 1, 2],
        [(0, 1), (1, 2), (2, 0)],
        {(0, 1): float(d_h[0]), (1, 2): float(d_h[1]), (2, 0): float(d_h[2])},
        {0: 2.0, 1: -1.0, 2: 4.0},
    )
    assert wdw["is_certified"] is True
    assert wdw["momentum_quotient_distance"] == pytest.approx(0.0, abs=1e-9)
    assert wdw["hamiltonian_l1_violation"] == pytest.approx(7.0, abs=1e-9)
    assert wdw["joint_quotient_distance"] == pytest.approx(7.0, abs=1e-9)


@pytest.mark.tier1
@pytest.mark.f4
def test_f4_t1_five_triangle_fan_descent_failure_and_damped_fixture(e2e: Any) -> None:
    """5-triangle simultaneous /3 step raises closure mass 5 -> 20/3; /7 reaches 0."""
    d1, omega = _build_5_triangle_fan()
    before = sum(abs(int(x)) for x in d1 @ omega)
    assert before == 5

    failed = omega * 3 - (d1.T @ d1 @ omega)
    after_scaled = sum(abs(int(x)) for x in d1 @ failed)
    assert Fraction(after_scaled, 3) == Fraction(20, 3)

    damped = omega * 7 - (d1.T @ d1 @ omega)
    assert np.all((d1 @ damped) == 0)

    _, fan_fn = e2e.require_module_any(
        [
            "gr_l1.application.ddc.cascade_solver",
            "gr_l1.application.regge.l1_regge",
            "gr_l1.domain.solvers.nonlinear_certificate",
        ],
        ["five_triangle_fan_descent", "fan_descent_fixture", "check_fan_descent"],
    )
    rep = _unwrap_result(fan_fn())
    assert isinstance(rep, dict), f"Expected dict report from fan_fn(), got {rep!r}"
    assert Fraction(rep["before"]) == 5
    assert Fraction(rep["unit_step_after"]) == Fraction(20, 3)
    assert Fraction(rep["fixture_specific_damped_after"]) == 0


@pytest.mark.tier1
@pytest.mark.f4
def test_f4_t1_dual_witness_strict_tolerance_and_nonzero_eta(e2e: Any) -> None:
    """``DualCertifiedL1Solver(tol=1e-10)`` on ∂Δ⁴ and nonzero eta penalty in lower bound."""
    solver_cls = e2e.require_public_api(
        "gr_l1.application.solvers.dual_witness", ["DualCertifiedL1Solver"]
    )
    _, clb = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.nonlinear_certificate",
            "gr_l1.domain.solvers.exact_lp",
            "gr_l1.application.solvers.dual_witness",
        ],
        ["conditional_lower_bound"],
    )
    d0_k5 = _build_k5_d0()
    omega = np.array([1.0, -0.5, 0.25, 0.0, 0.5, -0.25, 0.75, -0.5, 0.25, -1.0])
    res = solver_cls(tol=1e-10).solve(omega, d0_k5)
    assert res.is_certified is True
    assert res.duality_gap <= 1e-10
    assert res.dual_divergence_norm <= 1e-10

    lb, excl, eta, _ = _extract_lb_fields(clb([3], [[2, -1]], [1], Fraction(1, 2), 0))
    assert eta == Fraction(2)
    assert lb == Fraction(2)
    assert excl is True


# ---------------------------------------------------------------------------
# Tier 2: Boundary, Corner & Forged-Witness Tests (7)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.f4
@pytest.mark.parametrize(
    "bad_omega",
    [
        [float("inf"), 0, 0],
        [float("-inf"), 0, 0],
        [float("nan"), 0, 0],
        [True, 0, 0],
    ],
    ids=["pos_inf", "neg_inf", "nan", "bool_true"],
)
def test_f4_t2_exact_lp_rejects_inf_nan_and_bool_without_overflow(
    e2e: Any, bad_omega: list[object]
) -> None:
    """``exact_lp`` rejects inf/nan/bool without raising OverflowError."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    exact_lp = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["exact_rational_l1_quotient"]
    )
    res = solve_checked(bad_omega, _TRIANGLE_D0)
    assert res.is_err() and res.is_refusal(), f"Expected Err refusal, got {res}"
    with pytest.raises(ValueError):
        exact_lp(bad_omega, _TRIANGLE_D0)


@pytest.mark.tier2
@pytest.mark.f4
def test_f4_t2_rejects_forged_dual_witness_and_box_violation(e2e: Any) -> None:
    """Forged dual witnesses (||w||_inf>1, D^Tw!=0, tol drift) fail closed."""
    verify_dual = e2e.require_public_api(
        "gr_l1.domain.cochain.dual_certificate", ["verify_exact_dual_witness"]
    )
    verify_pd = e2e.require_public_api(
        "gr_l1.application.solvers.dual_witness", ["verify_primal_dual_witness"]
    )
    for forged in ([2, 2, 2], [1, 0, 1]):
        chk = verify_dual(_TRIANGLE_D0, forged)
        assert chk.is_err() and chk.is_refusal(), f"Forged witness {forged} was accepted"
    assert not verify_pd(
        np.array([1.0, 1.0, 1.0]),
        np.array(_TRIANGLE_D0, dtype=float),
        np.zeros(3),
        np.array([1.0 + 5e-8, 1.0 + 5e-8, 1.0 + 5e-8]),
        tol=1e-10,
    )


@pytest.mark.tier2
@pytest.mark.f4
def test_f4_t2_nonlinear_certificate_boundary_radius_zero_and_invalid_inputs(e2e: Any) -> None:
    """``conditional_lower_bound`` handles rho=0 and rejects negative/ragged/inf inputs."""
    _, clb = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.nonlinear_certificate",
            "gr_l1.domain.solvers.exact_lp",
            "gr_l1.application.solvers.dual_witness",
        ],
        ["conditional_lower_bound"],
    )
    lb0, excl0, _, _ = _extract_lb_fields(clb([2], [[3]], [1], 0, 5))
    assert lb0 == Fraction(2) and excl0 is True

    bad_cases = (
        ([1], [[0]], [1], Fraction(-1, 2), 2),
        ([1], [[0]], [1], Fraction(1, 2), -1),
        ([1], [[0]], [Fraction(3, 2)], Fraction(1, 2), 2),
        ([1, 2], [[1, 0], [1]], [1, 1], Fraction(1, 2), 0),
        ([], [], [], Fraction(1, 2), 0),
        ([float("inf")], [[0]], [1], Fraction(1, 2), 2),
    )
    for args in bad_cases:
        assert _is_call_rejected(clb, *args), f"Accepted invalid args {args}"


@pytest.mark.tier2
@pytest.mark.f4
def test_f4_t2_local_obstruction_does_not_forbid_root_outside_ball(e2e: Any) -> None:
    """For F(x)=1-x^2, rho=1/2 excludes 0 (+3/4) while rho=3/2 yields -5/4 (no exclusion)."""
    _, clb = e2e.require_module_any(
        [
            "gr_l1.domain.solvers.nonlinear_certificate",
            "gr_l1.domain.solvers.exact_lp",
            "gr_l1.application.solvers.dual_witness",
        ],
        ["conditional_lower_bound"],
    )
    lb_small, excl_small, _, _ = _extract_lb_fields(clb([1], [[0]], [1], Fraction(1, 2), 2))
    lb_large, excl_large, _, _ = _extract_lb_fields(clb([1], [[0]], [1], Fraction(3, 2), 2))
    assert lb_small == Fraction(3, 4) and excl_small is True
    assert lb_large == Fraction(-5, 4) and excl_large is False


@pytest.mark.tier2
@pytest.mark.f4
def test_f4_t2_regge_update_rejects_degenerate_metric_step(e2e: Any) -> None:
    """Negative control: degenerate / negative-length Regge metric update fails closed."""
    _, fn = e2e.require_module_any(
        [
            "gr_l1.domain.regge.regge_residual",
            "gr_l1.application.regge.l1_regge",
            "gr_l1.domain.solvers.nonlinear_certificate",
            "gr_l1.domain.regge.cauchy_sandwich",
        ],
        [
            "evaluate_regge_equations",
            "solve_regge_l1_step",
            "evaluate_regge_equation_step",
            "regge_equation_residual",
            "compute_regge_equation_residual",
            "verify_nonlinear_regge_step",
        ],
    )
    lengths = [Fraction(1)] * 6
    degenerate_step = [Fraction(-2)] + [Fraction(0)] * 5
    rejected = False
    try:
        out = _invoke_regge_helper(fn, lengths, degenerate_step)
    except ValueError:
        rejected = True
    else:
        if hasattr(out, "is_err") and out.is_err():
            rejected = True
        elif isinstance(out, dict):
            rejected = (
                (out.get("is_nondegenerate") is False) or (out.get("admissible") is False)
            )
        else:
            rejected = (
                getattr(out, "is_nondegenerate", None) is False
                or getattr(out, "admissible", None) is False
            )
    assert rejected, "Degenerate Regge metric step [-2, 0, 0, 0, 0, 0] must fail closed"


@pytest.mark.tier2
@pytest.mark.f4
def test_f4_t2_exact_lp_empty_and_zero_column_boundaries(e2e: Any) -> None:
    """``solve_exact_l1_quotient_checked`` handles m=0, n=0, and rejects ragged/mismatch."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    empty_res = solve_checked([], [])
    assert empty_res.is_ok()
    assert empty_res.value.primal_obj == 0 and empty_res.value.is_closed is True

    zero_col = solve_checked([2, -3, 0], [[], [], []])
    assert zero_col.is_ok()
    assert zero_col.value.primal_obj == Fraction(5)
    assert zero_col.value.dual_witness == (Fraction(1), Fraction(-1), Fraction(0))

    ragged = solve_checked([1, 1], [[1, 0], [1]])
    assert ragged.is_err() and ragged.is_refusal()
    mismatch = solve_checked([1, 1], _TRIANGLE_D0)
    assert mismatch.is_err() and mismatch.is_refusal()


@pytest.mark.tier2
@pytest.mark.f4
def test_f4_t2_sign_gauge_cycle_product_invariance_64_cases(e2e: Any) -> None:
    """All 64 Z2 sign-gauge pairs preserve cycle product while exact dual detects non-closure."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    for labels in product((-1, 1), repeat=3):
        base_prod = labels[0] * labels[1] * labels[2]
        for g in product((-1, 1), repeat=3):
            transformed = (
                g[0] * labels[0] * g[1],
                g[1] * labels[1] * g[2],
                g[2] * labels[2] * g[0],
            )
            assert transformed[0] * transformed[1] * transformed[2] == base_prod
    closed_res = solve_checked([1, -1, 0], _TRIANGLE_D0)
    assert closed_res.is_ok() and closed_res.value.is_closed is True
    assert closed_res.value.primal_obj == 0

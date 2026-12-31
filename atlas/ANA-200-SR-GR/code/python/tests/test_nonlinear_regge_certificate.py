"""Unit and negative-control tests for Features 7a, 7b, and 7c.

Covers:
- Feature 7a: conditional nonlinear L1 lower bound (exact Fraction, F(x)=1-x^2, refusals).
- Feature 7b: genuine 3D & 4D Regge equations (Schlafli derivative check, perturbed 3D
  equilibrium descent, local obstruction bound, Cayley-Menger/Gram admissibility refusals).
- Feature 7c: weighted dual box, exact_lp inf/NaN/ZeroDivisionError guards,
  dual_witness/degree2_dual_witness consolidation, and l1_topological_defects exactness.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import itertools
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from gr_l1.application.fences.l1_topological_defects import (
    compute_4d_chiral_winding_number,
    compute_non_resonant_defect_fraction,
    derive_cosmological_constant_residual,
    derive_fermion_mass_spectrum_lggr,
    evaluate_c3_hodge_split_inflation,
)
from gr_l1.application.regge.l1_regge import (
    ReggeL1StepResult,
    check_regge_metric_admissibility,
    evaluate_regge_equations,
    solve_regge_l1_step,
)
from gr_l1.application.solvers.degree2_dual_witness import (
    Degree2DualCertifiedL1Solver,
    Degree2L1QuotientResult,
    verify_degree2_primal_dual_witness,
)
from gr_l1.application.solvers.dual_witness import (
    DualCertifiedL1Solver,
    L1QuotientResult,
    verify_primal_dual_witness,
)
from gr_l1.domain.cochain.dual_certificate import (
    DivergenceFreeDual,
    PhiCertificate,
    verify_exact_dual_witness,
    verify_exact_primal_dual_certificate,
)
from gr_l1.domain.cochain.l1_seminorm import EdgeCochain
from gr_l1.domain.geometry.complex import (
    SimplicialComplex,
    build_4simplex_boundary_3sphere,
    build_5simplex_boundary_4sphere,
)
from gr_l1.domain.solvers.exact_lp import (
    exact_rational_l1_quotient,
    solve_exact_l1_quotient_checked,
)
from gr_l1.domain.solvers.nonlinear_certificate import (
    AnalyticPremiseStatus,
    NonlinearLowerBoundCertificate,
    conditional_lower_bound,
    evaluate_conditional_lower_bound,
    verify_quadratic_1d_fixture,
)

TRIANGLE_D0 = (
    (Fraction(-1), Fraction(1), Fraction(0)),
    (Fraction(0), Fraction(-1), Fraction(1)),
    (Fraction(1), Fraction(0), Fraction(-1)),
)


def _build_subdivided_regular_tetrahedron() -> tuple[
    SimplicialComplex,
    dict[tuple[int, int], float],
    set[tuple[int, int]],
    list[tuple[int, int]],
]:
    """Build a flat 3D regular outer tetrahedron subdivided at its barycenter."""
    tets = [
        (0, 1, 2, 4),
        (0, 1, 3, 4),
        (0, 2, 3, 4),
        (1, 2, 3, 4),
    ]
    comp = SimplicialComplex(max_dim=3, cells={3: tets})
    outer_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    inner_edges = [(i, 4) for i in range(4)]
    r_circum = math.sqrt(3.0 / 8.0)
    lengths = {e: 1.0 for e in outer_edges}
    for e in inner_edges:
        lengths[e] = r_circum
    return comp, lengths, set(outer_edges), inner_edges


# ---------------------------------------------------------------------------
# Feature 7a: Conditional Nonlinear L1 Lower Bound
# ---------------------------------------------------------------------------


def test_nonlinear_certificate_quadratic_1d_fixture() -> None:
    receipt = verify_quadratic_1d_fixture()
    assert receipt["status"] == "PASS"
    assert receipt["authority_effect"] == "None"
    half = receipt["radius_one_half"]
    full = receipt["radius_one"]
    assert isinstance(half, dict) and isinstance(full, dict)
    assert half["conditional_lower_bound"] == "3/4"
    assert half["excludes_zero_in_ball_if_remainder_bound_holds"] is True
    assert half["analytic_premise_status"] == "CALLER_MUST_SUPPLY_PROOF_OR_CERTIFIED_BOUND"
    assert full["conditional_lower_bound"] == "0"
    assert full["excludes_zero_in_ball_if_remainder_bound_holds"] is False


def test_nonlinear_certificate_eta_nonzero_and_zero_cols() -> None:
    res = evaluate_conditional_lower_bound(
        f0=[Fraction(3), Fraction(-1)],
        jacobian=[[Fraction(1), Fraction(0)], [Fraction(1), Fraction(2)]],
        witness=[Fraction(1), Fraction(-1, 2)],
        radius=Fraction(1, 4),
        remainder_M=Fraction(2),
    )
    assert res.is_ok()
    cert = res.value
    assert cert.dual_value == Fraction(7, 2)
    assert cert.jacobian_annihilation_error == Fraction(1)
    assert cert.conditional_lower_bound == Fraction(7, 2) - Fraction(1, 4) - Fraction(1, 16)
    assert cert.excludes_zero_in_ball_if_remainder_bound_holds is True
    assert (
        cert.analytic_premise_status
        is AnalyticPremiseStatus.CALLER_MUST_SUPPLY_PROOF_OR_CERTIFIED_BOUND
    )

    class SubCert(NonlinearLowerBoundCertificate):
        pass

    sub = SubCert(
        dual_value=cert.dual_value,
        jacobian_annihilation_error=cert.jacobian_annihilation_error,
        radius_l1=cert.radius_l1,
        remainder_M=cert.remainder_M,
        conditional_lower_bound=cert.conditional_lower_bound,
        excludes_zero_in_ball_if_remainder_bound_holds=(
            cert.excludes_zero_in_ball_if_remainder_bound_holds
        ),
    )
    assert cert != sub
    assert isinstance(hash(cert), int)

    zero_col_res = evaluate_conditional_lower_bound(
        f0=[2], jacobian=[[]], witness=[1], radius=Fraction(1, 2), remainder_M=2
    )
    assert zero_col_res.is_ok()
    assert zero_col_res.value.jacobian_annihilation_error == Fraction(0)
    assert zero_col_res.value.conditional_lower_bound == Fraction(7, 4)


@pytest.mark.parametrize(
    ("f0", "jac", "wit", "rad", "rem"),
    [
        ([], [], [], 1, 1),
        ([1, 2], [[1], [2]], [1], 1, 1),
        ([1, 2], [[1]], [1, 1], 1, 1),
        ([1, 2], [[1, 0], [0]], [1, 1], 1, 1),
        ([True], [[0]], [1], 1, 1),
        ([float("inf")], [[0]], [1], 1, 1),
        ([float("-inf")], [[0]], [1], 1, 1),
        ([float("nan")], [[0]], [1], 1, 1),
        (["1/0"], [[0]], [1], 1, 1),
        ([1], [[0]], [1], -1, 1),
        ([1], [[0]], [1], 1, -1),
        ([1], [[0]], [Fraction(5, 4)], 1, 1),
    ],
)
def test_nonlinear_certificate_refusals(
    f0: list[object],
    jac: list[list[object]],
    wit: list[object],
    rad: object,
    rem: object,
) -> None:
    res = evaluate_conditional_lower_bound(f0, jac, wit, rad, rem)
    assert res.is_err() and res.is_refusal()
    with pytest.raises(ValueError):
        conditional_lower_bound(f0, jac, wit, rad, rem)


# ---------------------------------------------------------------------------
# Feature 7b: Genuine 3D & 4D Regge Action Residual, Admissibility & L1 Step
# ---------------------------------------------------------------------------


def test_regge_3d_schlafli_derivative_matches_action_gradient() -> None:
    s3 = build_4simplex_boundary_3sphere()
    lengths = {tuple(sorted(e)): 1.0 + 0.03 * idx for idx, e in enumerate(s3.cells[1])}
    eval_res = evaluate_regge_equations(s3, lengths)
    assert eval_res.is_ok()
    ev = eval_res.value

    h = 1e-6
    for idx, edge in enumerate(ev.varied_edges):
        plus_len = dict(lengths)
        minus_len = dict(lengths)
        plus_len[edge] += h
        minus_len[edge] -= h
        g_plus = check_regge_metric_admissibility(s3, plus_len)
        g_minus = check_regge_metric_admissibility(s3, minus_len)
        assert g_plus.is_ok() and g_minus.is_ok()
        fd_grad = (g_plus.value.regge_action - g_minus.value.regge_action) / (2.0 * h)
        assert ev.residual[idx] == pytest.approx(fd_grad, abs=1e-7)


def test_regge_4d_schlafli_derivative_matches_action_gradient() -> None:
    s4 = build_5simplex_boundary_4sphere()
    all_edges = list(itertools.combinations(range(6), 2))
    lengths = {e: 1.0 for e in all_edges}
    lengths[(0, 1)] = 1.08
    lengths[(2, 3)] = 0.96

    eval_res = evaluate_regge_equations(s4, lengths)
    assert eval_res.is_ok()
    ev = eval_res.value

    h = 1e-6
    for idx, edge in enumerate(ev.varied_edges):
        plus_len = dict(lengths)
        minus_len = dict(lengths)
        plus_len[edge] += h
        minus_len[edge] -= h
        g_plus = check_regge_metric_admissibility(s4, plus_len)
        g_minus = check_regge_metric_admissibility(s4, minus_len)
        assert g_plus.is_ok() and g_minus.is_ok()
        fd_grad = (g_plus.value.regge_action - g_minus.value.regge_action) / (2.0 * h)
        assert ev.residual[idx] == pytest.approx(fd_grad, abs=1e-6)


def test_regge_3d_perturbed_equilibrium_l1_step_reduces_residual() -> None:
    comp, flat_lengths, boundary_edges, inner_edges = _build_subdivided_regular_tetrahedron()
    flat_eval = evaluate_regge_equations(
        comp, flat_lengths, boundary_hinges=boundary_edges, varied_edges=inner_edges
    )
    assert flat_eval.is_ok()
    assert flat_eval.value.residual_l1 < 1e-12

    perturbed = dict(flat_lengths)
    perturbed[(0, 4)] += 0.03
    perturbed[(1, 4)] -= 0.02
    basis = np.eye(len(inner_edges), dtype=float)
    step_res = solve_regge_l1_step(
        comp,
        perturbed,
        basis,
        radius_l1=0.2,
        boundary_hinges=boundary_edges,
        varied_edges=inner_edges,
    )
    assert step_res.is_ok()
    step = step_res.value
    assert isinstance(step, ReggeL1StepResult)
    assert step.proposed_metric_admissible is True
    assert step.is_lp_certified is True
    assert step.duality_gap < 1e-9
    assert step.initial_residual_l1 > 1e-2
    assert step.nonlinear_improved is True
    assert step.proposed_residual_l1 < 0.05 * step.initial_residual_l1


def test_regge_local_obstruction_wires_conditional_lower_bound() -> None:
    s3 = build_4simplex_boundary_3sphere()
    lengths = {tuple(sorted(e)): 1.0 for e in s3.cells[1]}
    basis = np.ones((len(s3.cells[1]), 1), dtype=float)
    step_res = solve_regge_l1_step(
        s3,
        lengths,
        basis,
        radius_l1=0.05,
        remainder_M=Fraction(10),
    )
    assert step_res.is_ok()
    step = step_res.value
    assert step.lower_bound_certificate is not None
    cert = step.lower_bound_certificate
    assert cert.excludes_zero_in_ball_if_remainder_bound_holds is True
    assert cert.conditional_lower_bound > 0
    assert (
        cert.analytic_premise_status
        is AnalyticPremiseStatus.CALLER_MUST_SUPPLY_PROOF_OR_CERTIFIED_BOUND
    )


def test_regge_admissibility_negative_controls() -> None:
    s3 = build_4simplex_boundary_3sphere()
    base = {tuple(sorted(e)): 1.0 for e in s3.cells[1]}

    for bad_val in (float("inf"), float("nan"), 0.0, -1.0, True):
        bad_len = dict(base)
        bad_len[(0, 1)] = bad_val  # type: ignore[assignment]
        res = check_regge_metric_admissibility(s3, bad_len)
        assert res.is_err() and res.is_refusal()

    # Violate triangle inequality / Cayley-Menger < 0 on (0,1,2,3)
    bad_cm = dict(base)
    bad_cm[(0, 1)] = 2.5
    res_cm = check_regge_metric_admissibility(s3, bad_cm)
    assert res_cm.is_err() and res_cm.is_refusal()
    assert res_cm.error.code == "DEGENERATE_OR_UNREALIZABLE_SIMPLEX"

    # Degenerate zero-volume coplanar tetrahedron (0,1,2,3): square of side 1 with diag sqrt(2)
    flat_tet = SimplicialComplex(max_dim=3, cells={3: [(0, 1, 2, 3)]})
    degen_len = {
        (0, 1): 1.0,
        (1, 2): 1.0,
        (2, 3): 1.0,
        (0, 3): 1.0,
        (0, 2): math.sqrt(2.0),
        (1, 3): math.sqrt(2.0),
    }
    res_degen = check_regge_metric_admissibility(flat_tet, degen_len)
    assert res_degen.is_err() and res_degen.is_refusal()
    assert res_degen.error.code == "DEGENERATE_OR_UNREALIZABLE_SIMPLEX"

    # Large update step breaking admissibility must refuse cleanly
    basis = np.zeros((len(s3.cells[1]), 1), dtype=float)
    basis[0, 0] = 1.0
    bad_step = solve_regge_l1_step(s3, base, basis, radius_l1=5.0)
    assert bad_step.is_err() and bad_step.is_refusal()


# ---------------------------------------------------------------------------
# Feature 7c: Weighted Dual Box, exact_lp inf Guard & Consolidation
# ---------------------------------------------------------------------------


def test_exact_lp_weighted_and_dual_certificate_fixture() -> None:
    omega = [2, -1, 4]
    weights = [3, 2, Fraction(1, 2)]
    res = exact_rational_l1_quotient(omega, TRIANGLE_D0, weights=weights)
    assert res.primal_obj == Fraction(5, 2)
    assert res.dual_obj == Fraction(5, 2)
    assert res.duality_gap == Fraction(0)
    assert res.is_certified is True
    assert res.weights == (Fraction(3), Fraction(2), Fraction(1, 2))
    assert verify_exact_dual_witness(TRIANGLE_D0, res.dual_witness, weights=weights).is_ok()
    assert verify_exact_primal_dual_certificate(
        TRIANGLE_D0, omega, res.primal_alpha, res.dual_witness, weights=weights
    ).is_ok()

    # Exact weighted fixture from checks.py:61
    chk = verify_exact_primal_dual_certificate(
        TRIANGLE_D0,
        omega=[2, -1, 4],
        alpha=[0, 2, 1],
        witness=[Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        weights=[3, 2, Fraction(1, 2)],
    )
    assert chk.is_ok() and chk.value == Fraction(5, 2)

    # Reject dual witness outside weighted box even when |y_i| <= 1
    bad_box = verify_exact_dual_witness(
        TRIANGLE_D0,
        [Fraction(3, 4), Fraction(3, 4), Fraction(3, 4)],
        weights=[3, 2, Fraction(1, 2)],
    )
    assert bad_box.is_err() and bad_box.is_refusal()

    # Accept |y_i| = 2 <= weight_i = 3
    ok_box = verify_exact_dual_witness(
        TRIANGLE_D0,
        [2, 2, 2],
        weights=[3, 3, 3],
    )
    assert ok_box.is_ok()


@pytest.mark.parametrize("bad_val", [float("inf"), float("-inf"), float("nan"), "1/0", True])
def test_exact_lp_refuses_non_finite_and_invalid_scalars(bad_val: object) -> None:
    res_w = solve_exact_l1_quotient_checked([bad_val, 0, 0], TRIANGLE_D0)
    assert res_w.is_err() and res_w.is_refusal()

    bad_d0 = [[bad_val, 1, 0], [0, -1, 1], [1, 0, -1]]
    res_d = solve_exact_l1_quotient_checked([0, 0, 0], bad_d0)
    assert res_d.is_err() and res_d.is_refusal()

    res_wt = solve_exact_l1_quotient_checked([1, 1, 1], TRIANGLE_D0, weights=[1, bad_val, 1])
    assert res_wt.is_err() and res_wt.is_refusal()

    with pytest.raises(ValueError):
        exact_rational_l1_quotient([bad_val, 0, 0], TRIANGLE_D0)


@pytest.mark.parametrize("bad_weight", [0, -1, Fraction(-1, 2)])
def test_weighted_dual_refuses_non_positive_weights(bad_weight: object) -> None:
    r1 = solve_exact_l1_quotient_checked([1, 1, 1], TRIANGLE_D0, weights=[1, bad_weight, 1])
    assert r1.is_err() and r1.is_refusal()

    r2 = verify_exact_dual_witness(TRIANGLE_D0, [0, 0, 0], weights=[1, bad_weight, 1])
    assert r2.is_err() and r2.is_refusal()


def test_dual_certificate_float_nan_inf_and_strict_tol_guards() -> None:
    b_mat = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    for bad in (float("nan"), float("inf"), float("-inf")):
        r_val = DivergenceFreeDual.try_create(b_mat, np.array([bad, 0.0, 0.0]))
        assert r_val.is_err() and r_val.is_refusal()
        r_wt = DivergenceFreeDual.try_create(
            b_mat, np.array([0.0, 0.0, 0.0]), weights=np.array([1.0, bad, 1.0])
        )
        assert r_wt.is_err() and r_wt.is_refusal()

    r_zero_wt = DivergenceFreeDual.try_create(
        b_mat, np.array([0.0, 0.0, 0.0]), weights=np.array([1.0, 0.0, 1.0])
    )
    assert r_zero_wt.is_err() and r_zero_wt.is_refusal()

    # PhiCertificate.verify(tol=1e-9) must NOT mask a 5e-8 divergence violation
    dual_5e8 = DivergenceFreeDual.create(b_mat, np.array([1.0, 1.0, 1.0 + 5e-8]), tol=1e-6)
    cert = PhiCertificate(
        phi1=3.0,
        residual=EdgeCochain(np.array([1.0, 1.0, 1.0])),
        dual=dual_5e8,
        dual_value=3.0 + 5e-8,
        B=b_mat,
        tol=1e-6,
        omega=EdgeCochain(np.array([1.0, 1.0, 1.0])),
        alpha=np.zeros(3),
    )
    assert cert.verify(tol=1e-6) is True
    assert cert.verify(tol=1e-9) is False


def test_dual_witness_consolidation_parity_and_edge_cases() -> None:
    d_mat = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    omega = np.array([2.0, -1.0, 4.0])
    s1 = DualCertifiedL1Solver(tol=1e-10)
    s2 = Degree2DualCertifiedL1Solver(tol=1e-10)
    r1 = s1.solve(omega, d_mat)
    r2 = s2.solve(omega, d_mat)
    assert isinstance(r1, L1QuotientResult) and isinstance(r2, Degree2L1QuotientResult)
    assert r1.primal_obj == pytest.approx(r2.primal_obj, abs=1e-12)
    assert r1.dual_obj == pytest.approx(r2.dual_obj, abs=1e-12)
    assert np.allclose(r1.dual_witness, r2.dual_witness, atol=1e-12)
    assert "num_edges" in r1.to_dict() and "num_vertices" in r1.to_dict()
    assert "num_triangles" in r2.to_dict() and "num_edges" in r2.to_dict()

    # n == 0 columns must work without SciPy empty-A_eq error
    d_empty_cols = np.zeros((3, 0), dtype=float)
    r_n0_1 = s1.solve(omega, d_empty_cols)
    r_n0_2 = s2.solve(omega, d_empty_cols)
    assert r_n0_1.is_certified is True and r_n0_2.is_certified is True
    assert r_n0_1.primal_obj == pytest.approx(7.0, abs=1e-12)
    assert r_n0_2.primal_obj == pytest.approx(7.0, abs=1e-12)

    for bad in (float("inf"), float("-inf"), float("nan")):
        with pytest.raises(ValueError):
            s1.solve(np.array([bad, 0.0, 0.0]), d_mat)
        with pytest.raises(ValueError):
            s2.solve(np.array([bad, 0.0, 0.0]), d_mat)
        assert (
            verify_primal_dual_witness(
                np.array([bad, 0.0, 0.0]), d_mat, np.zeros(3), np.zeros(3)
            )
            is False
        )
        assert (
            verify_degree2_primal_dual_witness(
                np.array([bad, 0.0, 0.0]), d_mat, np.zeros(3), np.zeros(3)
            )
            is False
        )


def test_l1_topological_defects_exactness_and_no_scipy_ast() -> None:
    res = derive_fermion_mass_spectrum_lggr(cochain_1cycle=[Fraction(1, 1000001), 0, 0])
    assert res["phi_l1_exact"] == "1/1000001"
    assert res["phi_l1_primitive_difference"] == pytest.approx(1.0 / 1000001.0, rel=1e-12)
    assert res["is_certified"] is True
    assert res["duality_gap"] == 0.0

    # AST check: l1_topological_defects.py must not import scipy
    mod_path = (
        Path(__file__).resolve().parents[2]
        / "src"
        / "gr_l1"
        / "application"
        / "fences"
        / "l1_topological_defects.py"
    )
    tree = ast.parse(mod_path.read_text(encoding="utf-8"), filename=str(mod_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not alias.name.startswith("scipy")
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert not node.module.startswith("scipy")

    with pytest.raises(ValueError):
        derive_cosmological_constant_residual(immirzi_gamma=0.0)
    with pytest.raises(ValueError):
        derive_cosmological_constant_residual(cell_volume_l_p4=-1.0)
    with pytest.raises(ValueError):
        derive_cosmological_constant_residual(immirzi_gamma=float("inf"))
    with pytest.raises(ValueError):
        evaluate_c3_hodge_split_inflation([float("nan"), 1.0, 0.0])
    with pytest.raises(ValueError):
        compute_4d_chiral_winding_number([float("inf"), 0.0])
    with pytest.raises(ValueError):
        compute_non_resonant_defect_fraction(n_edges=0)


def test_iter2_negative_controls_bool_tol_overflow_and_exact_lp_hash() -> None:
    d_mat = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    omega = np.array([2.0, -1.0, 4.0])

    with pytest.raises(ValueError):
        DualCertifiedL1Solver(tol=True).solve(omega, d_mat)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        Degree2DualCertifiedL1Solver(tol=True).solve(omega, d_mat)  # type: ignore[arg-type]
    assert (
        verify_primal_dual_witness(omega, d_mat, np.zeros(3), np.zeros(3), tol=True)  # type: ignore[arg-type]
        is False
    )
    assert (
        verify_degree2_primal_dual_witness(
            omega, d_mat, np.zeros(3), np.zeros(3), tol=True  # type: ignore[arg-type]
        )
        is False
    )

    for huge in (Fraction(10**400, 1), 10**400):
        with pytest.raises(ValueError):
            evaluate_c3_hodge_split_inflation([huge, 0, 0])
        with pytest.raises(ValueError):
            derive_fermion_mass_spectrum_lggr([huge, 0, 0])
        with pytest.raises(ValueError):
            compute_4d_chiral_winding_number([huge])  # type: ignore[list-item]

    weighted_res = exact_rational_l1_quotient(
        [2, -1, 4], TRIANGLE_D0, weights=[3, 2, Fraction(1, 2)]
    )
    assert isinstance(hash(weighted_res), int)
    unweighted_res = exact_rational_l1_quotient([1, 1, 1], TRIANGLE_D0)
    assert isinstance(hash(unweighted_res), int)

    bounded = solve_exact_l1_quotient_checked(
        [1, 1, 2], [[1], [1], [1]], max_iterations=0, weights=[2, 2, 2]
    )
    assert bounded.is_err() and bounded.is_refusal()
    assert bounded.error.code == "MAX_ITERATIONS_EXCEEDED"

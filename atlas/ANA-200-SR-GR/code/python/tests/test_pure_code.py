r"""
Unit tests for PO-012 / GR-002 cell growth engine, L1 structure, and pure diagnostics.
Enforces 95%+ production test coverage gate across modular components.
AuthorityEffect: None.
"""

import math

import numpy as np
import pytest

from gr_l1.application.ddc.growth_iterator import CellGrowthIterator
from gr_l1.application.fences.l1_topological_defects import (
    compute_4d_chiral_winding_number,
    compute_non_resonant_defect_fraction,
    evaluate_2simplex_face_inertia_transition,
)
from gr_l1.application.pipelines.higgs_certificate import generate_certificate
from gr_l1.application.pipelines.pure_diagnostics import (
    main as main_diagnostics,
)
from gr_l1.application.pipelines.pure_diagnostics import (
    run_ewsb_pure_diagnostic,
    run_fermion_pure_diagnostic,
    run_higgs_pure_diagnostic,
)
from gr_l1.application.regge.l1_regge import (
    ExternalBarberoImmirzi,
    compute_3d_regge_action_minimization,
    compute_4d_barbero_immirzi_regge_action,
    compute_regge_valency_deficit,
    evaluate_fixed_3d_valency_table,
    evaluate_fixed_4d_valency_table,
    solve_rational_affine_l1_ball_step,
)
from gr_l1.domain.cochain.l1_functor import evaluate_forgetful_functor_l1_l2
from gr_l1.domain.geometry.poset import Poset


def test_poset_creation_and_coboundary():
    edges = [(0, 1), (1, 2), (2, 0)]
    poset = Poset(num_vertices=3, edges=edges)
    assert poset.num_vertices == 3
    assert len(poset.edges) == 3
    section = np.array([1.0, 0.0, -1.0])
    cob = poset.coboundary(section)
    assert len(cob) == 3
    betti = poset.extract_betti_number()
    assert betti == 1


def test_poset_admissible_extensions():
    edges = [(0, 1), (1, 2), (2, 0)]
    poset = Poset(num_vertices=3, edges=edges)
    defect = np.array([2.0, -1.0, -1.0])
    exts = poset.get_admissible_extensions(defect)
    assert len(exts) > 0
    new_poset = poset.add_extensions(exts[:1])
    assert new_poset.num_vertices > 3


def test_growth_iterator_execution():
    edges = [(0, 1), (1, 2), (2, 0)]
    poset = Poset(num_vertices=3, edges=edges)
    iterator = CellGrowthIterator(max_steps=5)
    section = np.array([1.0, 0.0, -1.0])
    res = iterator.iterate(poset, section)
    assert res.final_poset is not None
    assert len(res.l1_norm_history) > 0


def test_growth_iterator_zero_defect():
    edges = [(0, 1), (1, 2), (2, 0)]
    poset = Poset(num_vertices=3, edges=edges)
    iterator = CellGrowthIterator()
    section = np.array([0.0, 0.0, 0.0])
    res = iterator.iterate(poset, section)
    assert res.converged is True


def test_regge_valency_deficit_angle():
    res = compute_regge_valency_deficit(valency=5)
    assert res["deficit_angle_exact"] == "pi/3"
    assert abs(res["deficit_angle_radians"] - math.pi / 3.0) < 1e-12
    assert abs(res["fractional_curvature"] - 1.0 / 6.0) < 1e-12


def test_2simplex_face_inertia_transition():
    res = evaluate_2simplex_face_inertia_transition()
    assert res["hollow_h1_rank"] == 1
    assert res["filled_h1_rank"] == 0
    assert res["hollow_massless_inertia"] == 0.0
    assert res["face_curvature_f"] == 3.0
    assert res["mass_inertia_gap"] == 9.0
    assert res["authority"] == "None"


def test_4d_chiral_winding_number():
    res = compute_4d_chiral_winding_number()
    assert res["topological_winding_number"] == 1
    assert res["chiral_winding_L"] == 1
    assert res["chiral_winding_R"] == -1
    assert res["is_topologically_quantized"] is True
    assert res["authority"] == "None"


def test_3d_simplicial_regge_action_minimization():
    res = compute_3d_regge_action_minimization(
        hinge_valencies=[5, 4, 6, 5],
        hinge_lengths=[1.0, 1.0, 1.0, 1.0],
    )
    assert res["optimization_dof"] == 0
    assert res["is_optimization"] is False
    assert res["model_scope"] == "fixed_valency_zero_dof_l1_evaluation"
    assert res["hinge_lengths"] == [1.0, 1.0, 1.0, 1.0]
    assert abs(res["dihedral_angle_rad"] - math.acos(1.0 / 3.0)) < 1e-12
    assert res["flat_hinge_valency"] > 5.0
    assert len(res["deficit_angles_rad"]) == 4
    assert res["authority"] == "None"

    ev_res = evaluate_fixed_3d_valency_table((4, 6), (1.0, 2.0))
    assert ev_res.is_ok()
    ev = ev_res.value
    assert ev.deficit_angles_rad[0] > 0 > ev.deficit_angles_rad[1]
    assert ev.weighted_abs_deficit - ev.signed_deficit_sum == pytest.approx(
        -4.0 * ev.deficit_angles_rad[1], abs=1e-12
    )


def test_4d_barbero_immirzi_regge_action():
    res = compute_4d_barbero_immirzi_regge_action(
        hinge_valencies_4d=[5, 4, 5, 4],
        triangle_areas=[1.0, 1.0, 1.0, 1.0],
        immirzi_gamma=0.274066,
    )
    assert abs(res["hyper_dihedral_angle_rad"] - math.acos(1.0 / 4.0)) < 1e-12
    assert res["flat_4d_hinge_valency"] < 5.0
    assert len(res["epsilon_4d_rad"]) == 4
    assert len(res["epsilon_dual"]) == 4
    assert res["classical_4d_action"] != res["total_4d_action"]
    assert res["authority"] == "None"

    with pytest.raises(ValueError, match="INVALID_IMMIRZI_GAMMA|positive finite"):
        compute_4d_barbero_immirzi_regge_action(immirzi_gamma=0.0)

    ev_no_gamma = evaluate_fixed_4d_valency_table((5,), (2.0,))
    ev_with_gamma = evaluate_fixed_4d_valency_table(
        (5,), (2.0,), gamma=ExternalBarberoImmirzi(0.274066, "legacy_test")
    )
    assert ev_no_gamma.is_ok() and ev_with_gamma.is_ok()
    assert ev_no_gamma.value.sine_ansatz is None
    assert ev_no_gamma.value.classical_4d_action == ev_with_gamma.value.classical_4d_action


def test_rational_affine_l1_ball_step():
    from fractions import Fraction

    # 1D active radius 1/3 vs inactive radius 3
    active = solve_rational_affine_l1_ball_step(
        [Fraction(2)], [[Fraction(1)]], Fraction(1, 3), "l1"
    )
    assert active.is_ok()
    assert active.value.direction == (Fraction(-1, 3),)
    assert active.value.affine_residual_l1 == Fraction(5, 3)
    assert active.value.affine_lower_bound == Fraction(5, 3)
    assert active.value.duality_gap == Fraction(0)

    inactive = solve_rational_affine_l1_ball_step([Fraction(2)], [[Fraction(1)]], Fraction(3), "l1")
    assert inactive.is_ok()
    assert inactive.value.direction == (Fraction(-2),)
    assert inactive.value.affine_residual_l1 == Fraction(0)

    # 2D l1 vs linf ball distinction: 5/2 vs 2
    b2 = [Fraction(3)]
    m2 = [[Fraction(1), Fraction(1)]]
    out_l1 = solve_rational_affine_l1_ball_step(b2, m2, Fraction(1, 2), "l1")
    out_linf = solve_rational_affine_l1_ball_step(b2, m2, Fraction(1, 2), "linf")
    assert out_l1.is_ok() and out_linf.is_ok()
    assert out_l1.value.affine_lower_bound == Fraction(5, 2)
    assert out_linf.value.affine_lower_bound == Fraction(2)

    bad = solve_rational_affine_l1_ball_step([2.0], [[1]], Fraction(1), "l1")  # type: ignore[list-item]
    assert bad.is_err() and bad.is_refusal()


def test_non_resonant_defect_fraction():
    res = compute_non_resonant_defect_fraction(n_edges=3, n_states_per_edge=2)
    assert res["total_configurations"] == 8
    assert res["resonant_configurations"] == 4
    assert res["non_resonant_configurations"] == 4
    assert res["non_resonant_fraction"] == 0.5


def test_forgetful_functor_l1_l2_information_loss():
    cochain = np.array([1.0, -1.0, 2.0, 0.5])
    res = evaluate_forgetful_functor_l1_l2(cochain)
    assert res["forgetful_functor_loss_certified"] is True
    assert res["information_loss"] > 0.0
    assert res["authority"] == "None"


def test_regge_valency_deficit_default_argument():
    res = compute_regge_valency_deficit(valency=5)
    assert res["deficit_angle_exact"] == "pi/3"


def test_pure_diagnostics_suite():
    fermion = run_fermion_pure_diagnostic()
    higgs = run_higgs_pure_diagnostic()
    ewsb = run_ewsb_pure_diagnostic()
    summary = main_diagnostics()

    assert fermion["extracted_hypercharge"] == 0.0
    assert fermion["status"] == "FAILED"
    assert higgs["r2_linear"] == pytest.approx(1.0, abs=1e-12)
    assert higgs["status"] == "FAILED"
    assert ewsb["deviation_pct"] > 99.0
    assert ewsb["status"] == "KILLED"
    assert summary["authority_effect"] == "None"


def test_higgs_pure_linear_certificate(tmp_path):
    cert = generate_certificate(tmp_path / "higgs_pure_linear_certificate.json")
    assert cert["r2_scores"]["r2_linear"] == 1.0
    assert cert["ray_grid_basis"] == "exact_rational_tenths_0_1_to_5_0"
    assert cert["claim_status"] == "FAILED"
    assert "sha256_fingerprint" in cert


def test_claim_vs_reality_plots_use_live_data(tmp_path):
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    from gr_l1.entrypoints.claim_vs_reality import generate_claim_vs_reality_plots
    from gr_l1.entrypoints.claim_vs_reality_plots import (
        plot_ewsb_scale_comparison,
        plot_free_parameters_comparison,
        plot_higgs_potential_comparison,
        plot_quantum_numbers_comparison,
    )

    fig, axes = plt.subplots(2, 2)
    custom_cert = {
        "ray_classification": "exact_coboundary_zero_ray",
        "r2_scores": {"r2_linear": 0.0, "r2_quadratic": 0.0, "r2_quartic": 0.0},
    }
    plot_higgs_potential_comparison(axes[0, 0], higgs_cert=custom_cert)
    measured_heights = [patch.get_height() for patch in axes[0, 0].containers[1]]
    assert measured_heights == [0.0, 0.0, 0.0]

    custom_diag = {
        "fermion": {
            "extracted_hypercharge": 0.0,
            "is_pure_topological_derivation": False,
            "raw_residual_mass_gaps": [0.0, 3.0],
        },
        "ewsb": {
            "natural_scale_gev": 2.0,
            "sm_scale_gev": 100.0,
            "injected_vev_gev": 100.0,
            "deviation_pct": 98.0,
            "status": "KILLED",
            "quarantine_verdict": "QUARANTINED_FALSIFIED",
        },
    }
    plot_ewsb_scale_comparison(axes[0, 1], diagnostics=custom_diag)
    ewsb_heights = [patch.get_height() for patch in axes[0, 1].containers[0]]
    assert ewsb_heights == [100.0, 2.0, 100.0]
    plot_free_parameters_comparison(axes[1, 0], diagnostics=custom_diag)
    plot_quantum_numbers_comparison(axes[1, 1], diagnostics=custom_diag)
    plt.close(fig)

    out_png = generate_claim_vs_reality_plots(tmp_path / "live_plots.png")
    assert out_png.is_file() and out_png.stat().st_size > 0

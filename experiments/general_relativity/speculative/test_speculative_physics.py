"""Unit, property-based (Hypothesis), and adversarial negative-control test suite for speculative/.

Covers all positive invariants plus every counterexample and numerical guard from
GR_REFACTOR_REVIEW_2026-11-26. AuthorityEffect: None.
"""

from __future__ import annotations

import dataclasses
import importlib
import math
from fractions import Fraction

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from . import (
    CausalEvent,
    CausalSet,
    CechCohomology,
    DecoherenceFunctional,
    DensityMatrix,
    DomainError,
    Err,
    Ok,
    QuantumPresheaf,
    _build_suite_receipt,
    compute_one_loop_betas,
    evaluate_double_slit_walk,
    evaluate_frustrated_ring_chsh,
    evaluate_gauge_structure_selection,
    evaluate_lieb_robinson_lightcone_bound,
    evaluate_observer_stability,
    evaluate_overlap_compatibility,
    evaluate_planck_scaling,
    evaluate_regge_planar_tiling,
    evaluate_rg_normality_attractor,
    evaluate_ring_rg_routes_on_section,
    evaluate_spectral_rg_commutativity,
    evaluate_transport_amplitude,
    evaluate_two_stage_rge_flow,
    heal_1d_obstruction,
    landau_presheaf_receipt,
    normality_error,
    partial_trace_qubits,
    rg_block_coarse_grain,
    run_presheaf_measure_audit,
    run_speculative_suite,
    schatten1_trace_distance,
    sweep_kinematic_alpha,
    verify_combinatorial_fourier_born,
    verify_holonomy_and_gauge_invariance,
)
from .spectral_rg_stability import landau_spectral_rg_receipt


def test_full_speculative_suite_and_evidence_bound_landau_gates() -> None:
    res = run_speculative_suite()
    assert isinstance(res, Ok)
    suite = res.value
    assert suite.all_landau_gates_passed
    assert len(suite.landau_receipts) == 6
    for receipt in suite.landau_receipts:
        assert receipt.status == "PASS"
        assert receipt.passed
        assert receipt.observations_checked >= 1
        assert receipt.authority_effect == "None"

    # Injecting a failing module receipt into _build_suite_receipt MUST flip all_landau_gates_passed
    injected_rgn = dataclasses.replace(
        suite.rg_normality, mean_pooling_endpoint_error_reduced=False
    )
    tampered_suite = _build_suite_receipt(
        suite.dimensional,
        suite.presheaf,
        suite.healing,
        suite.combinatorial_born,
        suite.double_slit,
        suite.chsh,
        injected_rgn,
        suite.rg_commutativity,
        suite.observer_stability,
        suite.transport_amplitude,
        suite.holonomy_gauge,
        suite.regge_tiling,
        suite.gauge_selection,
        suite.rge_flow,
        suite.lieb_robinson,
    )
    assert not tampered_suite.all_landau_gates_passed
    assert tampered_suite.landau_receipts[3].status == "FAIL"
    assert not tampered_suite.landau_receipts[3].passed


def test_flattened_orchestration_first_error_order_and_short_circuit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    spec_pkg = importlib.import_module(__package__ or "speculative")
    stage_names = (
        "evaluate_planck_scaling",
        "_run_default_presheaf",
        "heal_1d_obstruction",
        "verify_combinatorial_fourier_born",
        "evaluate_double_slit_walk",
        "evaluate_frustrated_ring_chsh",
        "evaluate_rg_normality_attractor",
        "evaluate_spectral_rg_commutativity",
        "evaluate_observer_stability",
        "evaluate_transport_amplitude",
        "verify_holonomy_and_gauge_invariance",
        "evaluate_regge_planar_tiling",
        "evaluate_gauge_structure_selection",
        "evaluate_two_stage_rge_flow",
        "evaluate_lieb_robinson_lightcone_bound",
    )
    for fail_idx, fail_name in enumerate(stage_names):
        calls: list[str] = []
        sentinel = Err(DomainError(f"ERR_{fail_idx}", fail_name), refusal=(fail_idx % 2 == 0))
        with monkeypatch.context() as mp:
            for idx, name in enumerate(stage_names):
                orig = getattr(spec_pkg, name)

                def _make_spy(
                    nm: str = name,
                    pos: int = idx,
                    fn: object = orig,
                    rec: list[str] = calls,
                    f_idx: int = fail_idx,
                    err_val: Err[DomainError] = sentinel,
                ) -> object:
                    def _spy() -> object:
                        rec.append(nm)
                        if pos == f_idx:
                            return err_val
                        return fn()  # type: ignore[operator]

                    return _spy

                mp.setattr(spec_pkg, name, _make_spy())
            mp.setattr(
                spec_pkg,
                "_build_suite_receipt",
                lambda *_a: (_ for _ in ()).throw(AssertionError("Must not build after Err")),
            )
            out = run_speculative_suite()
        assert out == sentinel
        assert calls == list(stage_names[: fail_idx + 1])


def test_dimensional_reduction_round_trip_and_extreme_scales() -> None:
    res = evaluate_planck_scaling()
    assert isinstance(res, Ok)
    r = res.value
    assert r.default_si_comparison_is_round_trip
    assert not r.independently_determines_si_constants
    assert r.si_c_rel_err < 1e-12
    assert r.si_hbar_rel_err < 1e-12
    assert r.si_g_rel_err < 1e-12
    assert r.legacy_h_missing_mass_ratio is not None and r.legacy_h_missing_mass_ratio > 5.0e4
    assert r.legacy_g_discrepancy_ratio is not None and r.legacy_g_discrepancy_ratio < 1.0e-50

    # Extreme scales l=t=m=1e-110 and l=t=m=1e110 have representable (c=1, G=1) without underflow
    tiny = evaluate_planck_scaling(1e-110, 1e-110, 1e-110)
    assert isinstance(tiny, Ok)
    assert abs(tiny.value.c_derived - 1.0) < 1e-14
    assert abs(tiny.value.g_derived - 1.0) < 1e-14
    assert abs(tiny.value.hbar_derived - 1e-220) <= 1e-232
    assert not tiny.value.default_si_comparison_is_round_trip

    huge = evaluate_planck_scaling(1e110, 1e110, 1e110)
    assert isinstance(huge, Ok)
    assert abs(huge.value.c_derived - 1.0) < 1e-14
    assert abs(huge.value.g_derived - 1.0) < 1e-14
    assert abs(huge.value.hbar_derived - 1e220) <= 1e208

    sweep = sweep_kinematic_alpha((1e-3, 1e-2))
    assert isinstance(sweep, Ok)
    ratio = sweep.value[1].kinematic_action_per_kg / sweep.value[0].kinematic_action_per_kg
    assert abs(ratio - 10.0) < 1e-12

    assert isinstance(evaluate_planck_scaling(lattice_spacing_m=True), Err)
    assert isinstance(evaluate_planck_scaling(tick_duration_s=-1.0), Err)
    assert isinstance(evaluate_planck_scaling(mass_scale_kg=float("nan")), Err)
    assert isinstance(sweep_kinematic_alpha(()), Err)


def test_presheaf_two_chain_sorkin_not_run_and_zero_weight_conditioning() -> None:
    # 2-chain diamond has < 3 chains: Sorkin I_3 must report NOT_RUN, and Landau gate must NOT pass
    diamond_events = (
        CausalEvent(0, (0.0,)),
        CausalEvent(1, (1.0,)),
        CausalEvent(2, (1.0,)),
        CausalEvent(3, (2.0,)),
    )
    cs_res = CausalSet.build(diamond_events, ((0, 1), (0, 2), (1, 3), (2, 3)))
    assert isinstance(cs_res, Ok)
    cs2 = cs_res.value

    audit2 = run_presheaf_measure_audit(cs2)
    assert isinstance(audit2, Ok)
    assert audit2.value.sorkin_triples_checked == 0
    assert audit2.value.sorkin_status == "NOT_RUN"
    assert audit2.value.sorkin_bilinear_identity_holds is None
    lr2 = landau_presheaf_receipt(audit2.value)
    assert lr2.status == "NOT_RUN"
    assert not lr2.passed

    # Orthogonal initial state producing zero total raw weight must set conditioning_defined=False
    ket_0 = DensityMatrix.pure_state((1.0, 0.0))
    ket_1 = DensityMatrix.pure_state((0.0, 1.0))
    assert isinstance(ket_0, Ok) and isinstance(ket_1, Ok)
    qp_orth = QuantumPresheaf(cs2)
    for ev in diamond_events:
        nxt = qp_orth.assign_state(ev, ket_0.value)
        assert isinstance(nxt, Ok)
        qp_orth = nxt.value
    zero_aud = run_presheaf_measure_audit(cs2, initial_state=ket_1.value, presheaf=qp_orth)
    assert isinstance(zero_aud, Ok)
    assert zero_aud.value.total_raw_weight == 0.0
    assert not zero_aud.value.conditioning_defined
    assert zero_aud.value.chain_probabilities is None


def test_presheaf_event_relabeling_invariance_and_permuted_partial_trace() -> None:
    # Review §2: Isomorphic 2-event chains (0 -> 10) vs (10 -> 0) with root |0>, added qubit |1>
    ket0 = DensityMatrix.pure_state((1.0, 0.0))
    ket01 = DensityMatrix.pure_state((0.0, 1.0, 0.0, 0.0))  # |0>_first |1>_second
    ket10 = DensityMatrix.pure_state((0.0, 0.0, 1.0, 0.0))  # |1>_first |0>_second
    assert isinstance(ket0, Ok) and isinstance(ket01, Ok) and isinstance(ket10, Ok)

    cs_a_res = CausalSet.build((CausalEvent(0), CausalEvent(10)), ((0, 10),))
    cs_b_res = CausalSet.build((CausalEvent(10), CausalEvent(0)), ((10, 0),))
    assert isinstance(cs_a_res, Ok) and isinstance(cs_b_res, Ok)

    qp_a0 = QuantumPresheaf(cs_a_res.value, event_indexed_qubits=True)
    qp_a1 = qp_a0.assign_state(CausalEvent(0), ket0.value)
    assert isinstance(qp_a1, Ok)
    qp_a2 = qp_a1.value.assign_state(CausalEvent(10), ket01.value)
    assert isinstance(qp_a2, Ok)

    qp_b0 = QuantumPresheaf(cs_b_res.value, event_indexed_qubits=True)
    qp_b1 = qp_b0.assign_state(CausalEvent(10), ket0.value)
    assert isinstance(qp_b1, Ok)
    # Sorted past of 0 in (10 -> 0) is (0, 10): factor 0 is |1>, factor 10 is |0> -> |10>
    qp_b2 = qp_b1.value.assign_state(CausalEvent(0), ket10.value)
    assert isinstance(qp_b2, Ok)

    assert CechCohomology(qp_a2.value).coboundary_l1_norm() == Ok(0.0)
    assert CechCohomology(qp_b2.value).coboundary_l1_norm() == Ok(0.0)

    df_a = DecoherenceFunctional(qp_a2.value, ket0.value, initial_factors=(0,))
    df_b = DecoherenceFunctional(qp_b2.value, ket0.value, initial_factors=(10,))
    w_a = df_a.born_weight((CausalEvent(0), CausalEvent(10)))
    w_b = df_b.born_weight((CausalEvent(10), CausalEvent(0)))
    assert isinstance(w_a, Ok) and isinstance(w_b, Ok)
    assert abs(w_a.value - 1.0) < 1e-12
    assert abs(w_b.value - 1.0) < 1e-12

    # Permuted partial_trace_qubits(rho_01, (0, 1), (1, 0)) must return |10><10|
    swapped = partial_trace_qubits(ket01.value, (0, 1), (1, 0))
    assert isinstance(swapped, Ok)
    dist_swapped = schatten1_trace_distance(swapped.value, ket10.value)
    assert isinstance(dist_swapped, Ok) and dist_swapped.value < 1e-12

    # Duplicate labels in keep_events must return Err (never ValueError)
    dup_res = partial_trace_qubits(ket01.value, (0, 1), (0, 0))
    assert isinstance(dup_res, Err) and dup_res.is_refusal()


def test_presheaf_nan_guards_incomplete_coverage_and_overlap_obstruction() -> None:
    # Review §2 & §9: NaN entry and NaN/negative tolerance rejected
    nan_dm = DensityMatrix(1, (complex("nan"),))
    assert isinstance(nan_dm.validate_physical_state(), Err)
    non_herm = DensityMatrix(2, (1.0, 4.0, 0.0, 0.0))
    assert isinstance(non_herm.validate_physical_state(float("nan")), Err)
    assert isinstance(non_herm.validate_physical_state(-1e-9), Err)

    # Unassigned 3-event chain must NOT receive normalized_restriction_defect == 0.0
    cs3_res = CausalSet.build(
        (CausalEvent(0), CausalEvent(1), CausalEvent(2)), ((0, 1), (1, 2))
    )
    assert isinstance(cs3_res, Ok)
    empty_cech = CechCohomology(QuantumPresheaf(cs3_res.value))
    rep = empty_cech.evaluate_defect_report()
    assert isinstance(rep, Ok)
    assert rep.value.status == "INCOMPLETE_ASSIGNMENT"
    assert rep.value.evaluated_edges == 0
    assert rep.value.missing_edges == 2
    assert rep.value.normalized_restriction_defect is None
    assert isinstance(empty_cech.normalized_restriction_defect(), Err)

    # Review "What I would build on": Hasse-compatible assignment with incompatible overlap (0,1)
    cs4_res = CausalSet.build(
        (CausalEvent(0), CausalEvent(1), CausalEvent(2), CausalEvent(3)),
        ((0, 2), (1, 2), (0, 3), (1, 3)),
    )
    assert isinstance(cs4_res, Ok)
    mm2 = DensityMatrix.maximally_mixed(2)
    ket0 = DensityMatrix.pure_state((1.0, 0.0))
    assert isinstance(mm2, Ok) and isinstance(ket0, Ok)

    # Event 2 past (0, 1, 2): diag(1/2, 0, 0, 1/2)_{01} tensor |0><0|_2
    mat_even = np.kron(np.diag([0.5, 0.0, 0.0, 0.5]), ket0.value.to_matrix())
    # Event 3 past (0, 1, 3): diag(0, 1/2, 1/2, 0)_{01} tensor |0><0|_3
    mat_odd = np.kron(np.diag([0.0, 0.5, 0.5, 0.0]), ket0.value.to_matrix())
    dm_even = DensityMatrix(8, tuple(complex(v) for v in mat_even.ravel()))
    dm_odd = DensityMatrix(8, tuple(complex(v) for v in mat_odd.ravel()))

    qp = QuantumPresheaf(cs4_res.value, event_indexed_qubits=True)
    for ev, st_dm in (
        (CausalEvent(0), mm2.value),
        (CausalEvent(1), mm2.value),
        (CausalEvent(2), dm_even),
        (CausalEvent(3), dm_odd),
    ):
        nxt = qp.assign_state(ev, st_dm)
        assert isinstance(nxt, Ok)
        qp = nxt.value

    ov = evaluate_overlap_compatibility(qp)
    assert isinstance(ov, Ok)
    assert ov.value.hasse_diagram_compatible
    assert abs(ov.value.hasse_coboundary_l1_norm) < 1e-12
    assert abs(ov.value.max_overlap_trace_distance - 1.0) < 1e-12
    assert not ov.value.overlap_compatible
    assert ov.value.hasse_compatible_but_overlap_infeasible


def test_combinatorics_path_gluing_parseval_and_double_slit_channels() -> None:
    heal = heal_1d_obstruction(1.0, -1.0, edge_tolerance=0.5)
    assert isinstance(heal, Ok)
    assert heal.value.l1_total_variation_conserved
    assert heal.value.final_max_edge_tension <= 0.5

    # Review §3: (steps=4, max_turns=1) has exactly 2 closed paths (++-- and --++)
    c4 = verify_combinatorial_fourier_born(steps=4, max_turns=1)
    assert isinstance(c4, Ok)
    assert c4.value.at_most_budget_closed_paths == 2
    assert c4.value.exact_budget_closed_paths == 2
    assert c4.value.glued_closed_path_count == 2
    assert c4.value.gluing_matches_endpoint_dp

    # Review §3 & §4: (steps=20, max_turns=10) -> exact=31,752 and at_most=108,254
    comb = verify_combinatorial_fourier_born(steps=20, max_turns=10, turn_budget_mode="at_most")
    assert isinstance(comb, Ok)
    assert comb.value.exact_budget_closed_paths == 31_752
    assert comb.value.at_most_budget_closed_paths == 108_254
    assert comb.value.glued_closed_path_count == 108_254
    assert comb.value.gluing_matches_endpoint_dp
    assert comb.value.laurent_constant_term_matches_sector_pairs
    assert comb.value.quadratic_matches_sector_pair_count
    assert comb.value.haar_gauge_shift_invariant
    assert comb.value.naive_nonorthogonal_eigenvector_factorization_fails
    assert comb.value.symmetrized_cholesky_norm_matches_quadratic_form

    comb_ex = verify_combinatorial_fourier_born(steps=20, max_turns=10, turn_budget_mode="exact")
    assert isinstance(comb_ex, Ok)
    assert comb_ex.value.glued_closed_path_count == 31_752

    # Review §8: One-slit unreachable case (4, 2, (0, 1)) must be refused
    one_slit = evaluate_double_slit_walk(4, 2, (0, 1))
    assert isinstance(one_slit, Err)
    assert one_slit.error.code == "UNREACHABLE_SLIT_CHANNEL"

    slit = evaluate_double_slit_walk(t_total=30, t_slits=15, slits=(-5, 5))
    assert isinstance(slit, Ok)
    assert slit.value.turns_vs_straights_max_diff < 1e-12
    assert slit.value.max_constructive_delta > 0.01
    assert slit.value.max_destructive_delta < 0.0
    assert slit.value.coin_is_unitary_at_alpha

    chsh = evaluate_frustrated_ring_chsh((5, 9, 21, 101))
    assert isinstance(chsh, Ok)
    assert chsh.value.all_violate_classical_2
    assert chsh.value.cosine_correlator_imported
    assert chsh.value.two_wall_variation_not_odd_ring_specific
    assert chsh.value.one_over_n_built_into_ansatz
    assert isinstance(evaluate_frustrated_ring_chsh((6,)), Err)


def test_spectral_rg_counterexamples_and_observer_threshold_calibration() -> None:
    # Review §9: steps=-1 must return Err (never negative-shift ValueError)
    assert isinstance(evaluate_rg_normality_attractor(steps=-1), Err)

    # Review §6: Normal permutation matrix mapped to non-normal operator under mean pooling
    perm = np.eye(8)[[2, 3, 0, 4, 1, 5, 6, 7]]
    assert normality_error(perm) == 0.0
    pooled = rg_block_coarse_grain(perm, "mean")
    assert isinstance(pooled, Ok)
    assert abs(normality_error(pooled.value) - 0.408248290463863) < 1e-12

    # Review §6: (16, 3, seed=0) reduces endpoint error while failing step-1 monotonicity
    rg_nonmono = evaluate_rg_normality_attractor(16, 3, seed=0)
    assert isinstance(rg_nonmono, Ok)
    assert rg_nonmono.value.mean_pooling_endpoint_error_reduced
    assert not rg_nonmono.value.mean_pooling_monotone_every_step
    assert rg_nonmono.value.dimensions == (16, 8, 4, 2)

    # Review §6: C_5 section (-1, -1, 0, -1, -1) has TV defect 0.0 but state L_inf discrepancy 0.25
    c5_cmp = evaluate_ring_rg_routes_on_section((-1.0, -1.0, 0.0, -1.0, -1.0), relax_steps=1)
    assert isinstance(c5_cmp, Ok)
    assert c5_cmp.value.coarse_evolve_section == (-0.75, -0.75, -1.0)
    assert c5_cmp.value.evolve_coarse_section == (-0.75, -1.0, -0.75)
    assert abs(c5_cmp.value.tv_relative_defect) < 1e-14
    assert abs(c5_cmp.value.state_linf_discrepancy - 0.25) < 1e-14
    assert c5_cmp.value.tv_agrees_while_states_differ

    comm = evaluate_spectral_rg_commutativity((5, 7, 9))
    assert isinstance(comm, Ok)
    assert comm.value.all_frustrated_tv_positive
    assert not comm.value.tv_agreement_implies_state_commutativity

    # Review §5: Default shared threshold vs rescaled thresholds (3, 3/sqrt(5), 3/5)
    obs_def = evaluate_observer_stability()
    assert isinstance(obs_def, Ok)
    assert obs_def.value.l1_post_repair_max_drift == 0.0
    assert obs_def.value.l1_pre_repair_max_drift > 0.0
    assert obs_def.value.l1_corrections == 100
    assert obs_def.value.l2_corrections == 0
    assert not obs_def.value.establishes_norm_uniqueness_under_rescaled_thresholds

    obs_cal = evaluate_observer_stability(
        thresholds=(3.0, 3.0 / math.sqrt(5.0), 3.0 / 5.0)
    )
    assert isinstance(obs_cal, Ok)
    assert obs_cal.value.l1_post_repair_max_drift == 0.0
    assert obs_cal.value.l2_post_repair_max_drift == 0.0
    assert obs_cal.value.linf_post_repair_max_drift == 0.0
    assert obs_cal.value.l2_corrections == 100
    assert obs_cal.value.linf_corrections == 100

    # PR #601 Finding 6: landau_spectral_rg_receipt must preserve caller stability_bound.
    obs_10 = evaluate_observer_stability(stability_bound=10.0, max_correction_budget=0)
    assert isinstance(obs_10, Ok)
    assert obs_10.value.stability_bound == 10.0
    gate_10 = landau_spectral_rg_receipt(obs_receipt=obs_10.value)
    assert gate_10.passed and gate_10.tolerance == 10.0

    forged = dataclasses.replace(
        obs_10.value, stability_bound=0.5, post_repair_l1_within_bound=True
    )
    assert not landau_spectral_rg_receipt(obs_receipt=forged).passed


def test_presheaf_incomplete_event_states_refused() -> None:
    # PR #601 Finding 5: unassigned isolated events must not yield is_global_section=True or PASS
    cs_res = CausalSet.build(
        (CausalEvent(0), CausalEvent(1), CausalEvent(2), CausalEvent(3)), ((0, 1),)
    )
    assert isinstance(cs_res, Ok)
    ket0 = DensityMatrix.pure_state((1.0, 0.0))
    assert isinstance(ket0, Ok)
    qp_part1 = QuantumPresheaf(cs_res.value).assign_state(CausalEvent(0), ket0.value)
    assert isinstance(qp_part1, Ok)
    qp_part2 = qp_part1.value.assign_state(CausalEvent(1), ket0.value)
    assert isinstance(qp_part2, Ok)

    cech_rep = CechCohomology(qp_part2.value).evaluate_defect_report()
    assert isinstance(cech_rep, Ok) and cech_rep.value.status == "COMPLETE"

    audit_err = run_presheaf_measure_audit(cs_res.value, presheaf=qp_part2.value)
    assert isinstance(audit_err, Err) and audit_err.is_refusal()
    assert audit_err.error.code == "INCOMPLETE_STATE_ASSIGNMENT"

    anti_res = CausalSet.build((CausalEvent(0), CausalEvent(1), CausalEvent(2)), ())
    assert isinstance(anti_res, Ok)
    anti_err = run_presheaf_measure_audit(
        anti_res.value, presheaf=QuantumPresheaf(anti_res.value)
    )
    assert isinstance(anti_err, Err) and anti_err.is_refusal()
    df_empty = DecoherenceFunctional(QuantumPresheaf(anti_res.value), ket0.value)
    assert isinstance(df_empty.born_weight((CausalEvent(0),)), Err)


def test_transport_large_n_and_holonomy_same_word_baseline() -> None:
    amp3 = evaluate_transport_amplitude(3)
    assert isinstance(amp3, Ok)
    assert amp3.value.angles_agree_at_n
    assert abs(amp3.value.amplitude_voronoi - 3.0 / math.pi) < 1e-14

    # Review §9: N = 10^9 must retain finite deficit ~8.22467e-19 and capacity ~30.03834 bits
    amp_big = evaluate_transport_amplitude(10**9)
    assert isinstance(amp_big, Ok)
    assert abs(amp_big.value.single_edge_deficit - 8.224670334241132e-19) < 1e-24
    assert abs(amp_big.value.shannon_capacity_bits_per_edge - 30.03833797487452) < 1e-12

    # Review §7: With V_1 = V_2 = V_3 = I_3 and non-commuting links, reversed same-word diff == 0
    i3 = np.eye(3, dtype=complex)
    p12 = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1]], dtype=complex) * np.diag([0.9, 0.8, 0.7])
    p23 = np.array([[0, 0, 1], [0, 1, 0], [1, 0, 0]], dtype=complex) * np.diag([0.85, 0.95, 0.75])
    p31 = np.array([[1, 0, 0], [0, 0, 1], [0, 1, 0]], dtype=complex) * np.diag([0.7, 0.9, 0.8])
    hol_id = verify_holonomy_and_gauge_invariance(
        links=(p12, p23, p31), gauge_frames=(i3, i3, i3)
    )
    assert isinstance(hol_id, Ok)
    assert hol_id.value.u3_nonscalar_forward_diff == 0.0
    assert hol_id.value.u3_nonscalar_reversed_same_word_diff == 0.0
    assert not hol_id.value.reversed_order_breaks_same_word_gauge

    hol_haar = verify_holonomy_and_gauge_invariance()
    assert isinstance(hol_haar, Ok)
    assert hol_haar.value.forward_order_gauge_invariant
    assert hol_haar.value.reversed_order_breaks_same_word_gauge
    assert hol_haar.value.unitary_attenuation_vanishes_on_half_turn
    assert hol_haar.value.wilson_trace_distinguishes_half_turn

    til = evaluate_regge_planar_tiling()
    assert isinstance(til, Ok)
    assert til.value.unique_triangle_tiling == (3, 6)
    assert not til.value.flat_regular_tiling_exists_in_3d_or_4d


def test_gauge_selection_rge_perturbativity_and_lieb_robinson_signal_floor() -> None:
    gau = evaluate_gauge_structure_selection()
    assert isinstance(gau, Ok)
    assert gau.value.conditional_on_supplied_rep_and_charge_data
    assert gau.value.weinberg_sin2_theta_gut == Fraction(3, 8)

    rge = evaluate_two_stage_rge_flow()
    assert isinstance(rge, Ok)
    assert rge.value.b_mssm == (Fraction(33, 5), Fraction(1, 1), Fraction(-3, 1))
    assert rge.value.b_sm == (Fraction(41, 10), Fraction(-19, 6), Fraction(-7, 1))
    assert rge.value.all_inverse_couplings_positive
    assert rge.value.all_couplings_within_perturbative_bound
    assert not rge.value.establishes_microcausality

    # Review §8: Near-pole input keeps inverse couplings > 0 while failing perturbativity
    # Set m_z_gev near the 1-loop QCD Landau pole so alpha_3^-1(M_Z) ~ 1e-6 -> alpha_s ~ 1e6
    a3_susy = (2.25 / (1.0 - 9.0 / math.pi**2)) + (-3.0 / (2.0 * math.pi)) * math.log(
        1.7e16 / 800.0
    )
    mz_near_pole = 800.0 * math.exp(-((a3_susy - 1e-6) * 2.0 * math.pi) / 7.0)
    near_pole = evaluate_two_stage_rge_flow(m_z_gev=mz_near_pole)
    assert isinstance(near_pole, Ok)
    assert near_pole.value.all_inverse_couplings_positive
    assert near_pole.value.alpha_s_mz > 1e5
    assert not near_pole.value.all_couplings_within_perturbative_bound

    # Review §9: NaN QED shift and empty Lieb-Robinson distances must return Err
    assert isinstance(evaluate_two_stage_rge_flow(qed_ir_shift=float("nan")), Err)
    assert isinstance(evaluate_lieb_robinson_lightcone_bound(distances=()), Err)

    # Review §8: Without signal_lower_bound, LR upper bound does not certify incompatibility
    lr_no_sig = evaluate_lieb_robinson_lightcone_bound()
    assert isinstance(lr_no_sig, Ok)
    assert lr_no_sig.value.upper_bound_exponentially_suppressed
    assert not lr_no_sig.value.incompatible_with_supplied_signal_floor
    assert not lr_no_sig.value.unconditionally_requires_v_lr_ge_c

    lr_with_sig = evaluate_lieb_robinson_lightcone_bound(signal_lower_bound=1e-3)
    assert isinstance(lr_with_sig, Ok)
    assert lr_with_sig.value.incompatible_with_supplied_signal_floor


def test_exact_type_value_object_and_numpy_array_equality() -> None:
    e1 = DomainError("CODE", "msg")
    e2 = DomainError("CODE", "msg")
    assert e1 == e2
    assert e1 != ("CODE", "msg")
    assert Ok(1) == Ok(1)
    assert Ok(1) != Ok(True)
    assert Err(e1, refusal=True) != Ok(e1)
    # Review §9: Ok(np.eye(2)) == Ok(np.eye(2)) must evaluate cleanly without ValueError
    assert Ok(np.eye(2)) == Ok(np.eye(2))
    assert Ok(np.eye(2)) != Ok(np.zeros((2, 2)))
    assert Ok(np.eye(2)) != Ok(np.eye(3))


@given(
    n_g=st.integers(min_value=1, max_value=10),
    n_h=st.integers(min_value=1, max_value=10),
)
@settings(max_examples=25)
def test_property_one_loop_beta_linearity_and_asymptotic_freedom(
    n_g: int, n_h: int
) -> None:
    b1_sm, b2_sm, b3_sm = compute_one_loop_betas(n_g, n_h, susy=False)
    b1_su, b2_su, b3_su = compute_one_loop_betas(n_g, n_h, susy=True)
    assert b3_sm == compute_one_loop_betas(n_g, 1, susy=False)[2]
    assert b3_su == compute_one_loop_betas(n_g, 1, susy=True)[2]
    assert (b3_su < 0) == (n_g <= 4)
    assert (b3_sm < 0) == (n_g <= 8)
    assert b1_su > b1_sm and b2_su > b2_sm

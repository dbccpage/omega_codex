"""Integration tests for multi-chapter canonical pipelines.

Pipelines:
1. Cut (Ch 1) -> Cochains (Ch 4) -> Quotient Observer (Ch 10) -> Calibration (Ch 13) -> Packet Adapter (Ch 19)
2. Succession DAG (Ch 6) -> Exact Duration (Ch 7) -> Weighted History (Ch 17) -> Lumpability (Ch 17)
3. Unitary Census (Ch 18) -> Sorkin Readout (Ch 19) -> POVM Non-Determination (Ch 19) -> Quantum Audit (Ch 18)
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.chapters.ch01_admitted_cut import PointedRelation, check_pointed_relation_predicates
from wdp.chapters.ch04_cochains_quotients import solve_triangle_circulation_certificate
from wdp.chapters.ch06_succession_order import is_reachability_strict_partial_order, tarjan_scc_condensation
from wdp.chapters.ch07_duration_clocks import check_exact_path_independence, duration_sum
from wdp.chapters.ch10_layered_observer import quotient_observer_bound
from wdp.chapters.ch12_observation_ladder import validate_observation_receipt
from wdp.chapters.ch13_measurement_extension import compose_affine_calibrations, verify_interval_order_preservation
from wdp.chapters.ch17_weighted_histories import (
    history_matrix_power_sum,
    matrix_lumpability_block_sums,
    verify_zerosumfree_semiring,
)
from wdp.chapters.ch18_quantum_audit import (
    census_gaussian_integer_2x2_unitaries,
    evaluate_ch18,
    kochen_specker_18_vectors_uncolorable,
    signed_shear_breaks_corner,
    verify_stochastic_and_permutation_inverse,
)
from wdp.chapters.ch19_unpaid_interfaces import (
    povm_does_not_determine_instrument,
    pr_box_missing_global_section,
    pythagorean_phase_no_square_root,
    sorkin_3path_alternating_sum,
)
from wdp.core import AuthorityEffect


def test_pipeline_cut_to_measurement_packet():
    """Pipeline 1: Cut -> Cochains -> Observer Bound -> Ladder Receipt -> Calibration."""
    # 1. Admitted Cut on carrier {0, 1}: distinct vertices
    rel = PointedRelation(carrier=(0, 1), relation=frozenset(), a=0, b=1)
    preds = check_pointed_relation_predicates(rel)
    assert preds["is_distinct"] is True

    # 2. Triangle cochain certificate
    res4 = solve_triangle_circulation_certificate()
    assert res4.phi1 == Fraction(2, 1)

    # 3. Observer quotient bound
    phi_o = quotient_observer_bound(res4.phi1)
    assert phi_o <= res4.phi1

    # 4. Ladder receipt validation (5 stages)
    receipt = {
        "1_interaction": {"sensor": "probe_0", "timestamp": 100},
        "2_registration": {"carrier_id": "c_alpha", "mark": "mark_0"},
        "3_typed_witness": {"witness_digest": "a" * 64},
        "4_recomparison": {"recompared": True, "delta": 0},
        "5_evaluator_result": {"status": "ACCEPT", "authority_effect": "NONE"},
    }
    ladder_res = validate_observation_receipt(receipt)
    assert ladder_res.is_ok
    assert ladder_res.authority_effect == AuthorityEffect.NONE

    # 5. Measurement calibration recurrence
    stages = [
        (Fraction(1, 1), Fraction(0, 1), Fraction(1, 10), Fraction(1, 20), Fraction(1, 50)),
        (Fraction(2, 1), Fraction(1, 10), Fraction(1, 20), Fraction(1, 20), Fraction(1, 50)),
    ]
    x_k, r_k = compose_affine_calibrations(stages, Fraction(0, 1), Fraction(1, 100))
    assert r_k > Fraction(0, 1)


def test_pipeline_succession_to_lumpability():
    """Pipeline 2: Succession DAG -> Duration Clocks -> Weighted Histories -> Lumpability."""
    # 1. Succession DAG: 3-stage chain
    vertices = (0, 1, 2, 3)
    edges = ((0, 1), (1, 2), (2, 3))
    tr, irrefl = is_reachability_strict_partial_order(vertices, edges)
    assert tr is True
    assert irrefl is True

    # 2. Exact Duration Clocks
    step_durations = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    total_dur = duration_sum(step_durations)
    assert total_dur == Fraction(1, 1)

    # Exact potential path independence
    potential = {0: Fraction(0, 1), 1: Fraction(1, 3), 2: Fraction(2, 3), 3: Fraction(1, 1)}
    assert check_exact_path_independence(potential, (0, 1, 2, 3), (0, 3)) is True

    # 3. Weighted History transition matrix
    # Lumpable 3-state chain to 2-block partition: {0}, {1, 2}
    mat = (
        (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(0, 1), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0, 1), Fraction(1, 2), Fraction(1, 2)),
    )
    # Check semiring zerosumfree property
    weights = (mat[0][0], mat[0][1], mat[0][2])
    assert verify_zerosumfree_semiring(weights) is True

    # Check 2-step power
    p2_00 = history_matrix_power_sum(mat, 0, 0, 2)
    assert p2_00 == Fraction(1, 4)

    # 4. Lumpability reduction to quotient
    partition = (frozenset([0]), frozenset([1, 2]))
    lumpable, b_mat = matrix_lumpability_block_sums(mat, partition)
    assert lumpable is True
    assert len(b_mat) == 2
    # Block 0: row 0 -> sum in block 0 is 1/2, sum in block 1 is 1/4 + 1/4 = 1/2
    assert b_mat[0] == (Fraction(1, 2), Fraction(1, 2))
    # Block 1: rows 1 and 2 -> sum in block 0 is 0, sum in block 1 is 1/2 + 1/2 = 1
    assert b_mat[1] == (Fraction(0, 1), Fraction(1, 1))


def test_pipeline_quantum_audit_to_interference():
    """Pipeline 3: Classical Corner -> Sorkin Readout -> POVM Non-Determination -> Quantum Audit."""
    # 1. Classical corner: all Gaussian integer unitaries are monomial
    census = census_gaussian_integer_2x2_unitaries()
    assert census["unitaries_found"] == 32
    assert census["all_unitaries_are_monomial"] is True

    # 2. Sorkin higher-order interference audit
    amps = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    # Standard Born rule (power=2) yields zero 3-path interference
    i3_born = sorkin_3path_alternating_sum(amps, power=2)
    assert i3_born == Fraction(0, 1)

    # Quartic generalized rule (power=4) yields nonzero 3-path interference
    i3_quartic = sorkin_3path_alternating_sum(amps, power=4)
    assert i3_quartic != Fraction(0, 1)

    # 3. Contextuality & POVM underdetermination
    pr_res = pr_box_missing_global_section()
    assert pr_res["violates_classical_bound"] is True
    assert pr_res["has_nonnegative_global_table"] is False

    povm_res = povm_does_not_determine_instrument()
    assert povm_res["povm_underdetermines_instrument"] is True
    assert povm_res["states_are_parallel"] is False

    # 4. Full Chapter 18 audit evaluation
    audit_res = evaluate_ch18()
    assert audit_res.is_ok
    assert audit_res.authority_effect == AuthorityEffect.NONE

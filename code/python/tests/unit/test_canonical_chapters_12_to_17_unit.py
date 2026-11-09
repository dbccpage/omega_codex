"""Unit tests for Canonical Chapters 12 through 17.

Tier 1: Local invariants, exact rational identities, and zero external I/O.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.chapters import (
    compose_affine_calibrations,
    evaluate_ch12,
    evaluate_ch13,
    evaluate_ch14,
    evaluate_ch15,
    evaluate_ch16,
    evaluate_ch17,
    function_descends_obstruction,
    history_matrix_power_sum,
    matrix_lumpability_block_sums,
    normalized_chain_contraction_check,
    observer_report_simulation,
    presentation_blind_spot,
    subspace_injectivity_elimination,
    validate_observation_receipt,
    verify_authority_isolation,
    verify_interval_order_preservation,
    verify_no_auth_standing_coercion,
    verify_zerosumfree_semiring,
)
from wdp.core import AuthorityEffect, RefusalCode


def test_ch12_observation_ladder_and_receipts():
    """Verify 5-stage observation ladder receipt validation and authority isolation."""
    valid_receipt = {
        "1_interaction": {"event": "hit"},
        "2_registration": {"mark": "m1"},
        "3_typed_witness": {"digest": "x" * 64},
        "4_recomparison": {"diff": 0},
        "5_evaluator_result": {"status": "ACCEPT"},
    }
    val = validate_observation_receipt(valid_receipt)
    assert val.is_ok
    assert val.value["authority_effect"] == AuthorityEffect.NONE

    # Incomplete receipt fails
    bad_receipt = {"1_interaction": {"event": "hit"}}
    bad_val = validate_observation_receipt(bad_receipt)
    assert not bad_val.is_ok
    assert bad_val.code == RefusalCode.SCOPE_VIOLATION

    assert verify_no_auth_standing_coercion() is True

    res = evaluate_ch12()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch13_measurement_and_affine_calibration():
    """Verify affine error recurrence and strict interval ordering."""
    # 1-stage: x1 = 2*x0 + 1, r1 = (2 + 1/10)*r0 + 1/10*|x0| + 1/5 + 0
    stages = [(Fraction(2, 1), Fraction(1, 1), Fraction(1, 10), Fraction(1, 5), Fraction(0, 1))]
    x_out, r_out = compose_affine_calibrations(stages, Fraction(2, 1), Fraction(1, 10))
    # x = 2*2 + 1 = 5
    # r = (2 + 1/10)*(1/10) + 1/10 * 2 + 1/5 = 21/100 + 20/100 + 20/100 = 61/100
    assert x_out == Fraction(5, 1)
    assert r_out == Fraction(61, 100)

    # Interval separation: [0, 2] vs [3, 5] -> separated
    assert verify_interval_order_preservation(Fraction(1, 1), Fraction(1, 1), Fraction(4, 1), Fraction(1, 1)) is True
    # Overlapping: [0, 3] vs [2, 5] -> not separated
    assert verify_interval_order_preservation(Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(2, 1)) is False

    res = evaluate_ch13()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch14_self_reference_and_awareness_boundaries():
    """Verify presentation blind spots and subspace injectivity."""
    q = {"a": "p", "b": "p"}
    f = {"p": 123}
    assert presentation_blind_spot(q, f, "a", "b") is True

    # Subspace injectivity with trivial intersection
    y_b = ((Fraction(1, 1), Fraction(0, 1)),)
    k_b = ((Fraction(0, 1), Fraction(1, 1)),)
    triv, c = subspace_injectivity_elimination(y_b, k_b)
    assert triv is True
    assert c == Fraction(1, 1)

    res = evaluate_ch14()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch15_authority_isolation_and_simulation():
    """Verify authority isolation check and observer simulation commuting diagram."""
    assert verify_authority_isolation("any_token") is True

    obs1 = {0: "yes", 1: "no"}
    obs2 = {100: "TRUE", 200: "FALSE"}
    adapter = {0: 100, 1: 200}
    decoder = {"yes": "TRUE", "no": "FALSE"}
    assert observer_report_simulation(obs1, obs2, adapter, decoder) is True

    res = evaluate_ch15()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch16_spatial_diagnostics_and_contractions():
    """Verify fiber constancy theorem and chain contraction retraction identities."""
    states = (0, 1)
    pres = ("p",)
    q = {0: "p", 1: "p"}

    # Target constant on fiber => descends
    desc1, obs1 = function_descends_obstruction(states, pres, q, {0: "v", 1: "v"})
    assert desc1 is True
    assert len(obs1) == 0

    # Target varying on fiber => does not descend
    desc2, obs2 = function_descends_obstruction(states, pres, q, {0: "v1", 1: "v2"})
    assert desc2 is False
    assert (0, 1) in obs2

    # Retraction condition r * i = I
    i = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)), (Fraction(0, 1), Fraction(0, 1)))
    r = ((Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)))
    assert normalized_chain_contraction_check(i, r) is True

    res = evaluate_ch16()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch17_weighted_histories_and_lumpability():
    """Verify history matrix powers, zerosumfree property, and lumpability."""
    M = (
        (Fraction(1, 1), Fraction(2, 1)),
        (Fraction(0, 1), Fraction(1, 1)),
    )
    # M^2 = [[1, 4], [0, 1]]
    assert history_matrix_power_sum(M, 0, 1, 2) == Fraction(4, 1)
    # M^3 = [[1, 6], [0, 1]]
    assert history_matrix_power_sum(M, 0, 1, 3) == Fraction(6, 1)

    assert verify_zerosumfree_semiring((Fraction(0, 1), Fraction(0, 1))) is True
    assert verify_zerosumfree_semiring((Fraction(1, 2), Fraction(0, 1))) is True

    # Lumpable 2-state identity matrix partitioned into singletons
    part = (frozenset({0}), frozenset({1}))
    is_lump, B = matrix_lumpability_block_sums(M, part)
    assert is_lump is True

    res = evaluate_ch17()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE

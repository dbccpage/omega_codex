"""Adversarial mutation tests targeting Canonical Chapters 1-22.

Tests adversarial perturbations, float injections, mutated certificates,
and forged role coercions to verify fail-closed semantics across all chapters.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.canonical_chapters import evaluate_canonical_chapter
from wdp.chapters.ch01_admitted_cut import PointedRelation, enumerate_pointed_relations
from wdp.chapters.ch02_residuals_witness import WitnessRole, adapt_witness_role, create_typed_witness
from wdp.chapters.ch04_cochains_quotients import solve_triangle_circulation_certificate
from wdp.chapters.ch07_duration_clocks import check_exact_path_independence, duration_sum
from wdp.chapters.ch08_multiplicity_weight import normalize_finite_weights
from wdp.chapters.ch10_layered_observer import quotient_observer_bound
from wdp.chapters.ch12_observation_ladder import validate_observation_receipt
from wdp.chapters.ch13_measurement_extension import compose_affine_calibrations
from wdp.chapters.ch16_spatial_curvature import function_descends_obstruction, normalized_chain_contraction_check
from wdp.chapters.ch17_weighted_histories import history_matrix_power_sum
from wdp.chapters.ch18_quantum_audit import verify_stochastic_and_permutation_inverse
from wdp.core import RefusalCode, Refused


def test_float_injection_firewall_duration_sum():
    """Passing a float to duration_sum must trigger TypeError via float firewall."""
    float_durations = (1.0, 0.5)
    with pytest.raises(TypeError, match="Float rejected"):
        duration_sum(float_durations)  # type: ignore[arg-type]


def test_float_injection_firewall_normalize_weights():
    """Passing floats to normalize_finite_weights must trigger TypeError via float firewall."""
    float_weights = (1.5, 2.5)
    with pytest.raises(TypeError, match="Float rejected"):
        normalize_finite_weights(float_weights)  # type: ignore[arg-type]


def test_float_injection_firewall_affine_calibration():
    """Passing floats to compose_affine_calibrations must trigger TypeError via float firewall."""
    stages = [(1.0, 0.0, 0.1, 0.0, 0.0)]
    with pytest.raises(TypeError, match="Float rejected"):
        compose_affine_calibrations(stages, Fraction(0, 1), Fraction(1, 10))  # type: ignore[arg-type]


def test_float_injection_firewall_observer_quotient():
    """Passing floats to quotient_observer_bound must trigger TypeError via float firewall."""
    with pytest.raises(TypeError, match="Float rejected"):
        quotient_observer_bound(1.5)  # type: ignore[arg-type]


def test_negative_entry_stochastic_matrix_refused():
    """Matrix with negative entries must be rejected by stochastic matrix verifier."""
    # Column sums to 1, but has negative entry: col 0 has 2, -1
    bad_mat = (
        (Fraction(2, 1), Fraction(0, 1)),
        (Fraction(-1, 1), Fraction(1, 1)),
    )
    is_stoch, is_perm = verify_stochastic_and_permutation_inverse(bad_mat)
    assert is_stoch is False
    assert is_perm is False


def test_non_column_sum_one_stochastic_matrix_refused():
    """Matrix whose columns do not sum to 1 must be rejected by stochastic matrix verifier."""
    bad_sum_mat = (
        (Fraction(1, 2), Fraction(0, 1)),
        (Fraction(1, 2), Fraction(2, 1)),
    )
    is_stoch, is_perm = verify_stochastic_and_permutation_inverse(bad_sum_mat)
    assert is_stoch is False
    assert is_perm is False


def test_non_congruent_quotient_target_fails_to_descend():
    """A target function that varies on quotient fibers must produce a non-empty obstruction set."""
    states = (0, 1, 2, 3)
    presentations = ("p0", "p1")
    # Fiber p0: {0, 1}; Fiber p1: {2, 3}
    q = {0: "p0", 1: "p0", 2: "p1", 3: "p1"}
    # Target assigns different values to fiber members 0 and 1
    bad_target = {0: 100, 1: 999, 2: 200, 3: 200}

    descends, obstr = function_descends_obstruction(states, presentations, q, bad_target)
    assert descends is False
    assert len(obstr) > 0
    assert (0, 1) in obstr or (1, 0) in obstr


def test_negative_calibration_radius_raises():
    """Initial negative error radius must raise ValueError."""
    stages = [(Fraction(1, 1), Fraction(0, 1), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10))]
    with pytest.raises(ValueError, match="Initial radius must be non-negative"):
        compose_affine_calibrations(stages, Fraction(0, 1), Fraction(-1, 10))


def test_forged_role_coercion_refused():
    """Attempting cross-role coercion without registered adapter must return RefusalCode.SCOPE_VIOLATION."""
    token_res = create_typed_witness(WitnessRole.REGISTRATION, "tag_0", {"val": 1})
    assert token_res.is_ok
    outcome = adapt_witness_role(
        token_res.value,
        WitnessRole.EVALUATION,
        declared_hypotheses=(),
    )
    assert not outcome.is_ok
    assert isinstance(outcome, Refused)
    assert outcome.code == RefusalCode.SCOPE_VIOLATION


def test_observation_ladder_missing_stage_refused():
    """Omitting an observation ladder stage must return RefusalCode.SCOPE_VIOLATION."""
    # Missing stage 4_recomparison
    bad_receipt = {
        "1_interaction": {"sensor": "probe_0"},
        "2_registration": {"carrier_id": "c0"},
        "3_typed_witness": {"digest": "abc"},
        "5_evaluator_result": {"status": "ACCEPT"},
    }
    outcome = validate_observation_receipt(bad_receipt)
    assert not outcome.is_ok
    assert isinstance(outcome, Refused)
    assert outcome.code == RefusalCode.SCOPE_VIOLATION


def test_float_injection_firewall_canonical_chapter_evaluator():
    """Float chapter numbers must return Refused(SCOPE_VIOLATION)."""
    for bad_ch in [1.0, 2.0, 4.0, 18.0, 22.0, 2.5, float("nan"), float("inf")]:
        out = evaluate_canonical_chapter(bad_ch)  # type: ignore[arg-type]
        assert not out.is_ok
        assert isinstance(out, Refused)
        assert out.code == RefusalCode.SCOPE_VIOLATION


def test_float_injection_firewall_stochastic_permutation_inverse():
    """Passing float entries to verify_stochastic_and_permutation_inverse must raise TypeError."""
    bad_mat = ((1.0, 0.0), (0.0, 1.0))
    with pytest.raises(TypeError, match="Float rejected"):
        verify_stochastic_and_permutation_inverse(bad_mat)  # type: ignore[arg-type]

    bad_sub_mat = ((Fraction(1, 1), 0.5), (Fraction(0, 1), Fraction(1, 1)))
    with pytest.raises(TypeError, match="Float rejected"):
        verify_stochastic_and_permutation_inverse(bad_sub_mat)  # type: ignore[arg-type]


def test_float_injection_firewall_normalized_chain_contraction():
    """Passing float entries to normalized_chain_contraction_check must raise TypeError."""
    inc = ((1.0,), (0.0,))
    ret = ((Fraction(1, 1), Fraction(0, 1)),)
    with pytest.raises(TypeError, match="Float rejected"):
        normalized_chain_contraction_check(inc, ret)  # type: ignore[arg-type]

    inc_exact = ((Fraction(1, 1),), (Fraction(0, 1),))
    ret_bad = ((1.0, 0.0),)
    with pytest.raises(TypeError, match="Float rejected"):
        normalized_chain_contraction_check(inc_exact, ret_bad)  # type: ignore[arg-type]


def test_float_injection_firewall_history_matrix_power_sum():
    """Passing float matrix or float indices/steps to history_matrix_power_sum must raise TypeError."""
    bad_mat = ((1.0, 0.5), (0.0, 1.0))
    with pytest.raises(TypeError, match="Float rejected"):
        history_matrix_power_sum(bad_mat, 0, 1, 2)  # type: ignore[arg-type]

    exact_mat = ((Fraction(1, 1), Fraction(1, 2)), (Fraction(0, 1), Fraction(1, 1)))
    with pytest.raises(TypeError, match="Non-integer rejected in numeric role"):
        history_matrix_power_sum(exact_mat, 0.0, 1, 2)  # type: ignore[arg-type]
    with pytest.raises(TypeError, match="Non-integer rejected in numeric role"):
        history_matrix_power_sum(exact_mat, 0, 1, 2.0)  # type: ignore[arg-type]


def test_float_injection_firewall_exact_path_independence():
    """Passing float potential values to check_exact_path_independence must raise TypeError."""
    bad_pot = {0: 0.0, 1: 1.5, 2: 3.0}
    with pytest.raises(TypeError, match="Float rejected"):
        check_exact_path_independence(bad_pot, (0, 1, 2), (0, 2))  # type: ignore[arg-type]


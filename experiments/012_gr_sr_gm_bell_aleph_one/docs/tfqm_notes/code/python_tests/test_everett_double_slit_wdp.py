"""Package tests for the Everett, double-slit, and WDP controls.

Each numeric check calls a shipped function. Expected fractions are the
statement of the witness, not a second implementation of the arithmetic.
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from python.double_slit_complementarity_control import (
    cleared_duality,
    complementarity_squares,
    controlled_phase_flip_gap,
    dephasing_off_diagonals,
    dilation_block,
    dilation_is_orthogonal,
    eraser_marginals,
    eraser_unconditional,
    mixed_detector_gap,
    non_establishment,
    sorkin_i3,
)
from python.everettian_deutsch_wallace_control import (
    coherent_reversal_witness,
    deutsch_wallace_counterexample,
    golden_obstruction,
    golden_polynomial,
    golden_weight,
)
from python.exact_carriers import QSqrt2, QSqrt5, require_rational
from python.wdp_generator_crosswalk_control import (
    evaluate_wdp_crosswalk,
    exponent_selects_two,
    leibniz_holds,
    quarter_turn,
    rational_chsh_bounds,
    rotation_population_witness,
    sample_pair,
)


def test_dw_conjugate_sigma_a_squared() -> None:
    report = deutsch_wallace_counterexample()
    assert report["a"] == QSqrt2.of(Fraction(-3, 17), Fraction(-8, 17))
    assert report["cleared_square"] == QSqrt2.of(137, 48)
    assert report["denominator"] == 289
    assert report["a_squared"] == QSqrt2.of(Fraction(137, 289), Fraction(48, 289))
    assert report["in_unit_interval"] is True
    conjugate = report["conjugate_a_squared"]
    assert conjugate == QSqrt2.of(Fraction(137, 289), Fraction(-48, 289))
    assert conjugate == report["a_squared"].galois_conjugate()
    assert report["conjugate_in_unit_interval"] is True


def test_golden_polynomial_has_no_rational_root() -> None:
    report = golden_obstruction()
    assert report["no_rational_root"] is True
    assert all(value != 0 for _, value in report["candidate_values"])
    weight = golden_weight()
    assert weight == QSqrt5.of(Fraction(1, 2), Fraction(1, 10))
    assert weight.is_rational() is False
    assert golden_polynomial(weight) == QSqrt5.of(0)
    assert report["polynomial_at_weight"] == QSqrt5.of(0)


def test_slit_duality_nine_tenths_one_tenth() -> None:
    equal_v, equal_d = complementarity_squares(Fraction(1, 2), Fraction(1, 2), 1)
    assert equal_v == 1
    assert equal_d == 0
    assert equal_v + equal_d == 1
    visibility, distinguishability = complementarity_squares(Fraction(9, 10), Fraction(1, 10), 1)
    assert visibility == Fraction(9, 25)
    assert distinguishability == Fraction(16, 25)
    assert visibility + distinguishability == 1
    assert visibility == Fraction(3, 5) ** 2
    assert distinguishability == Fraction(4, 5) ** 2
    vis_num, dist_num, mass = cleared_duality(9, 1, 10, 1)
    assert (vis_num, dist_num, mass) == (36, 64, 100)
    assert vis_num + dist_num == mass


def test_rotation_population_witness_splits_the_fiber() -> None:
    report = rotation_population_witness()
    assert report["shared_report"] == (Fraction(9, 25), Fraction(16, 25))
    assert report["populations_input_minus"] == report["shared_report"]
    assert report["input_populations_agree"] is True
    assert report["rotated_plus"] == (Fraction(-7, 25), Fraction(24, 25))
    assert report["populations_plus"] == (Fraction(49, 625), Fraction(576, 625))
    assert report["rotated_minus"] == (Fraction(1), Fraction(0))
    assert report["populations_minus"] == (Fraction(1), Fraction(0))
    assert report["interference_plus"] == Fraction(-288, 625)
    assert report["interference_minus"] == Fraction(288, 625)
    assert report["plus_decomposition"] == Fraction(49, 625)
    assert report["minus_decomposition"] == Fraction(1)
    assert report["section_prediction"] == report["populations_plus"]
    assert report["section_prediction"] != report["populations_minus"]
    assert report["section_misses_other"] is True


def test_controlled_phase_flip_splits_visibility_from_trace_norm() -> None:
    report = controlled_phase_flip_gap(
        Fraction(9, 10),
        Fraction(1, 10),
        (Fraction(3, 4), Fraction(1, 4)),
    )
    assert report["phase_factor"] == Fraction(1, 2)
    assert report["coherence_square"] == Fraction(1, 4)
    assert report["visibility_square"] == Fraction(9, 100)
    assert report["distinguishability"] == Fraction(4, 5)
    assert report["distinguishability_square"] == Fraction(16, 25)
    assert report["distinguishability_square"] == Fraction(64, 100)
    assert report["trace_norm"] == Fraction(4, 5)
    assert report["sum"] == Fraction(73, 100)
    assert report["gap"] == Fraction(27, 100)
    assert report["visibility_square"] != 1 - report["distinguishability_square"]


def test_eraser_unconditional_weights_conditionals() -> None:
    report = eraser_unconditional(1, 1, 1, Fraction(1, 2))
    assert report["plus"] == 4
    assert report["minus"] == 0
    assert report["unconditional"] == report["f_u"]
    assert report["unconditional"] == 2
    other = eraser_unconditional(1, 1, 1, Fraction(1, 4))
    assert other["unconditional"] == Fraction(1)
    assert other["unconditional"] != other["f_u"]


def test_mixed_detector_gap_is_strict() -> None:
    gap = mixed_detector_gap(Fraction(9, 10), Fraction(1, 10), 1, Fraction(1, 4))
    assert gap["attenuated_visibility"] == Fraction(9, 100)
    assert gap["pure_distinguishability"] == Fraction(16, 25)
    assert gap["retained_sum"] == Fraction(73, 100)
    assert gap["gap"] == Fraction(27, 100)
    assert gap["gap"] > 0


def test_dilation_and_three_step_dephasing() -> None:
    operator = dilation_block()
    assert operator[0] == (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    assert operator[1] == (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    assert operator[2] == (Fraction(0), Fraction(0), Fraction(3, 5), Fraction(-4, 5))
    assert operator[3] == (Fraction(0), Fraction(0), Fraction(4, 5), Fraction(3, 5))
    assert dilation_is_orthogonal(operator) is True
    assert dephasing_off_diagonals(3) == (Fraction(3, 10), Fraction(9, 50), Fraction(27, 250))


def test_eraser_marginal_sum() -> None:
    report = eraser_marginals(1, 1, 1)
    assert report["plus"] == 4
    assert report["minus"] == 0
    assert report["f_u"] == 2
    assert report["sum"] == 2 * report["f_u"]


def test_ds_non_establishments_and_bool_refusal() -> None:
    for tag in ("DS-05", "DS-06", "DS-07"):
        record = non_establishment(tag)
        assert record["id"] == tag
        assert record["status"] == "non-establishment"
    with pytest.raises(ValueError):
        non_establishment("DS-99")
    with pytest.raises(TypeError):
        non_establishment(True)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        require_rational(True)
    with pytest.raises(TypeError):
        require_rational(False)
    with pytest.raises(TypeError):
        cleared_duality(True, 1, 1, 1)  # type: ignore[arg-type]


def test_coherent_reversal_differs_from_record_discard() -> None:
    report = coherent_reversal_witness()
    assert report["start_offdiag"] == 12
    assert report["recorded"] == (3, 0, 0, 4)
    assert report["recorded_offdiag"] == 0
    assert report["restored"] == (3, 0, 4, 0)
    assert report["restored_offdiag"] == 12
    assert report["coherent_populations"] == (9, 0, 16, 0)
    assert report["discard_populations"] == (9, 0, 0, 16)
    assert report["discard_matches_coherent"] is False


def test_wdp_leibniz_and_exponent() -> None:
    generator = quarter_turn()
    left, right = sample_pair()
    assert leibniz_holds(generator, left, right) is True
    defects = exponent_selects_two()
    assert defects[1] == 7 - 5
    assert defects[2] == 0
    assert defects[3] != 0
    assert defects[4] == 337 - 625
    bounds = rational_chsh_bounds()
    assert bounds["value"] == Fraction(14, 5)
    assert bounds["square"] == Fraction(196, 25)
    assert bounds["above_two"] is True
    assert bounds["square_below_eight"] is True
    report = evaluate_wdp_crosswalk()
    assert report["ok"] is True


def test_sorkin_i3_vanishes_for_exclusive_additivity() -> None:
    assert sorkin_i3(1, 1, 1, 2, 2, 2, 3) == 0
    assert sorkin_i3(1, 1, 1, 2, 2, 2, 4) == 1

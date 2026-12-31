"""Generated fillings on one boundary. The held-out vector is fixed first."""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.presheaf.boundary_filling import (
    CONNECTED_FAMILY,
    HELD_OUT_CONNECTED_FILLING,
    IN_SPAN_FILLING,
    NULL_COEFFICIENTS,
    OUT_OF_SPAN_FILLING,
    PRODUCT_PREPARATIONS,
    REVIEW_RESIDUAL_GRAM,
    counting_inner,
    generated_family_report,
    gram_by_counting_inner,
)
from gr_l1.domain.result import Err, Ok
from gr_l1.domain.solvers.gram_audit import gram_schur_report


def test_held_out_is_declared_before_the_residual() -> None:
    assert HELD_OUT_CONNECTED_FILLING == (2, 1, 1)
    assert CONNECTED_FAMILY[1] == HELD_OUT_CONNECTED_FILLING
    assert counting_inner(HELD_OUT_CONNECTED_FILLING, HELD_OUT_CONNECTED_FILLING) == 6


def test_generated_family_is_not_complete_and_residuals_match() -> None:
    outcome = generated_family_report()
    assert isinstance(outcome, Ok)
    report = outcome.value
    assert report.held_out_connected_filling == (2, 1, 1)
    assert report.boundary_sites == (0, 1, 2)
    assert report.null_coefficients == NULL_COEFFICIENTS
    assert report.null_combination == (Fraction(0), Fraction(0), Fraction(0))
    assert report.independent_product_indices == (0, 1)
    assert report.in_span_direct_residual == (0, 0, 0)
    assert report.held_out_direct_residual == (0, 0, 1)
    assert report.out_of_span_direct_residual == (0, 0, 2)
    assert report.direct_residual_gram == REVIEW_RESIDUAL_GRAM
    assert report.audit_matches_counting_gram is True
    assert report.schur_rank == 1
    assert report.rank_product == 2
    assert report.rank_total == 3
    assert report.rank_total == report.rank_product + report.schur_rank
    assert report.complete_for_generated_family is False
    assert report.in_span_control_complete is True
    assert report.out_of_span_control_complete is False
    assert report.indefinite_control_code == "INDEFINITE_GRAM"
    assert report.authority_effect == "None"
    assert "this family only" in report.scope


def test_counting_gram_is_independent_of_the_schur_helper() -> None:
    vectors = PRODUCT_PREPARATIONS + CONNECTED_FAMILY
    counting = gram_by_counting_inner(vectors)
    assert counting[0][0] == 1
    assert counting[2][2] == 2
    assert counting[3][0] == counting_inner(IN_SPAN_FILLING, PRODUCT_PREPARATIONS[0])
    audited = gram_schur_report(counting, 3)
    assert isinstance(audited, Ok)
    assert audited.value.residual_gram == REVIEW_RESIDUAL_GRAM
    assert audited.value.complete_for_supplied_connected_preparations is False


def test_negative_gram_is_refused() -> None:
    refused = gram_schur_report([[1, 0], [0, -1]], 1)
    assert isinstance(refused, Err)
    assert refused.error.code == "INDEFINITE_GRAM"


def test_positivity_sample_is_the_sum_of_squares() -> None:
    sample = (-1, 2, -3)
    assert counting_inner(sample, sample) == 14
    assert counting_inner((0, 0, 0), (0, 0, 0)) == 0
    assert OUT_OF_SPAN_FILLING[2] == 2

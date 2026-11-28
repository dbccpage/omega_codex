"""Unit tests for ``gr_l1.domain.solvers.gram_audit``."""

from __future__ import annotations

from fractions import Fraction

import pytest

from gr_l1.domain.result import Ok
from gr_l1.domain.solvers.gram_audit import (
    GramSchurCertificate,
    evaluate_gram_residual,
    gram_residual,
)


def _dot_gram(vectors: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((x * y for x, y in zip(u, v, strict=True)), Fraction(0)) for v in vectors]
        for u in vectors
    ]


def test_singular_gpp_schur_residual_and_reordering() -> None:
    products = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0)],
    ]
    fillings = [
        [Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(2)],
    ]
    inc = gram_residual(_dot_gram(products + fillings), 3)
    assert inc["independent_product_indices"] == [0, 1]
    assert inc["rank_product"] == 2
    assert inc["rank_total"] == 3
    assert inc["additional_independent_directions"] == 1
    assert inc["complete_for_supplied_connected_preparations"] is False
    assert inc["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]]

    reordered = gram_residual(_dot_gram([products[2], products[0], products[1]] + fillings), 3)
    assert reordered["residual_gram"] == inc["residual_gram"]

    comp = gram_residual(_dot_gram(products + fillings[:1]), 3)
    assert comp["residual_gram"] == [["0"]]
    assert comp["complete_for_supplied_connected_preparations"] is True


def test_c2_tensor_c2_incomplete_sample_vs_full_product_basis() -> None:
    sampled = gram_residual([[1, 0], [0, 1]], 1)
    assert sampled["residual_gram"] == [["1"]]
    assert sampled["complete_for_supplied_connected_preparations"] is False

    full_vecs = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    full_res = gram_residual(_dot_gram(full_vecs), 4)
    assert full_res["residual_gram"] == [["0"]]
    assert full_res["complete_for_supplied_connected_preparations"] is True


def test_boundary_product_counts_and_certificate_equality() -> None:
    r0 = evaluate_gram_residual([["1", "0"], ["0", "2"]], 0)
    r0_int = evaluate_gram_residual([[1, 0], [0, 2]], 0)
    assert isinstance(r0, Ok) and isinstance(r0_int, Ok)
    assert isinstance(r0.value, GramSchurCertificate)
    assert r0.value == r0_int.value
    assert hash(r0.value) == hash(r0_int.value)
    assert r0.value.to_dict()["residual_gram"] == [["1", "0"], ["0", "2"]]
    assert r0.value.complete_for_supplied_connected_preparations is False

    rn = gram_residual([[1, 0], [0, 2]], 2)
    assert rn["residual_gram"] == []
    assert rn["additional_independent_directions"] == 0
    assert rn["complete_for_supplied_connected_preparations"] is True


@pytest.mark.parametrize(
    ("bad_gram", "bad_p"),
    [
        ([[1.0, 0.0], [0.0, 1.0]], 1),
        ([[True, False], [False, True]], 1),
        ([[1, 2], [2, 1]], 1),
        ([[1, 1], [0, 1]], 1),
        ([[0, 1], [1, 1]], 1),
        ([[1, 0], [0]], 1),
        ([["bad_rational"]], 0),
        ([[1, 0], [0, 1]], True),
        ([[1, 0], [0, 1]], -1),
        ([[1, 0], [0, 1]], 3),
    ],
)
def test_refuses_non_exact_indefinite_asymmetric_and_out_of_bounds_inputs(
    bad_gram: list[list[object]], bad_p: int
) -> None:
    rop = evaluate_gram_residual(bad_gram, bad_p)
    assert rop.is_err() and rop.is_refusal()
    with pytest.raises(ValueError):
        gram_residual(bad_gram, bad_p)

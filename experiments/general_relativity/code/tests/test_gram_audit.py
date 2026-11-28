"""Unit tests for ``gr_l1.domain.solvers.gram_audit``."""

from __future__ import annotations

from fractions import Fraction

import pytest

from gr_l1.domain.solvers.gram_audit import gram_residual


def _dot_gram(vectors: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((x * y for x, y in zip(u, v, strict=True)), Fraction(0)) for v in vectors]
        for u in vectors
    ]


def _value(result: object) -> dict[str, object]:
    assert getattr(result, "is_ok")()
    value = result.value  # type: ignore[attr-defined]
    assert isinstance(value, dict)
    return value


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
    inc = _value(gram_residual(_dot_gram(products + fillings), 3))
    assert inc["independent_product_indices"] == [0, 1]
    assert inc["rank_product"] == 2
    assert inc["rank_total"] == 3
    assert inc["additional_independent_directions"] == 1
    assert inc["complete_for_supplied_connected_preparations"] is False
    assert inc["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]]

    reordered = _value(
        gram_residual(_dot_gram([products[2], products[0], products[1]] + fillings), 3)
    )
    assert reordered["residual_gram"] == inc["residual_gram"]

    comp = _value(gram_residual(_dot_gram(products + fillings[:1]), 3))
    assert comp["residual_gram"] == [["0"]]
    assert comp["complete_for_supplied_connected_preparations"] is True


def test_c2_tensor_c2_incomplete_sample_vs_full_product_basis() -> None:
    sampled = _value(gram_residual([[1, 0], [0, 1]], 1))
    assert sampled["residual_gram"] == [["1"]]
    assert sampled["complete_for_supplied_connected_preparations"] is False

    full_vecs = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    full_res = _value(gram_residual(_dot_gram(full_vecs), 4))
    assert full_res["residual_gram"] == [["0"]]
    assert full_res["complete_for_supplied_connected_preparations"] is True


def test_boundary_product_counts_agree_for_text_and_int_entries() -> None:
    text = _value(gram_residual([["1", "0"], ["0", "2"]], 0))
    ints = _value(gram_residual([[1, 0], [0, 2]], 0))
    assert text == ints
    assert text["residual_gram"] == [["1", "0"], ["0", "2"]]
    assert text["complete_for_supplied_connected_preparations"] is False

    full = _value(gram_residual([[1, 0], [0, 2]], 2))
    assert full["residual_gram"] == []
    assert full["additional_independent_directions"] == 0
    assert full["complete_for_supplied_connected_preparations"] is True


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
    refused = gram_residual(bad_gram, bad_p)
    assert refused.is_err() and refused.is_refusal()

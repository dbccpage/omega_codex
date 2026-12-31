"""Unit tests for ``gr_l1.domain.solvers.gram_audit``."""

from __future__ import annotations

from fractions import Fraction

import pytest

from gr_l1.domain.result import DomainError, Ok, Result
from gr_l1.domain.solvers.gram_audit import (
    GramSchurReport,
    gram_residual,
    gram_schur_from_vectors,
    gram_schur_report,
)


def _dot_gram(vectors: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((x * y for x, y in zip(u, v, strict=True)), Fraction(0)) for v in vectors]
        for u in vectors
    ]


def _value(result: Result[dict[str, object], DomainError]) -> dict[str, object]:
    assert isinstance(result, Ok)
    assert isinstance(result.value, dict)
    return result.value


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


def test_gram_schur_report_and_from_vectors_exact_trace_and_rank() -> None:
    products = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0)],
    ]
    connected = [
        [Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(2)],
    ]
    rep_res = gram_schur_from_vectors(products, connected)
    assert isinstance(rep_res, Ok)
    rep = rep_res.value
    assert isinstance(rep, GramSchurReport)
    assert rep.rank_product == 2
    assert rep.rank_total == 3
    assert rep.schur_rank == 1
    assert rep.schur_trace == Fraction(5, 1)
    assert rep.independent_product_indices == (0, 1)
    assert rep.complete_for_supplied_connected_preparations is False
    assert rep.authority_effect == "None"
    assert rep.residual_gram == (
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(2)),
        (Fraction(0), Fraction(2), Fraction(4)),
    )

    rep2_res = gram_schur_report(_dot_gram(products + connected), 3)
    assert isinstance(rep2_res, Ok)
    assert rep == rep2_res.value
    assert hash(rep) == hash(rep2_res.value)

    class SubReport(GramSchurReport):
        pass

    sub = SubReport(
        residual_gram=rep.residual_gram,
        schur_rank=rep.schur_rank,
        schur_trace=rep.schur_trace,
        independent_product_indices=rep.independent_product_indices,
        rank_product=rep.rank_product,
        rank_total=rep.rank_total,
        complete_for_supplied_connected_preparations=rep.complete_for_supplied_connected_preparations,
    )
    assert rep != sub


def test_gram_schur_from_vectors_boundary_and_refusal_cases() -> None:
    empty_conn = gram_schur_from_vectors([[1, 0], [0, 1]], [])
    assert isinstance(empty_conn, Ok)
    assert empty_conn.value.schur_rank == 0
    assert empty_conn.value.schur_trace == Fraction(0)
    assert empty_conn.value.residual_gram == ()

    empty_prod = gram_schur_from_vectors([], [[1, 0], [0, 2]])
    assert isinstance(empty_prod, Ok)
    assert empty_prod.value.schur_rank == 2
    assert empty_prod.value.schur_trace == Fraction(5)

    for p_vecs, c_vecs, code in [
        ([], [], "EMPTY_GRAM"),
        ([[1, 0]], [[1, 0, 0]], "DIMENSION_MISMATCH"),
        ([[1.0, 0]], [[0, 1]], "FLOAT_NOT_ALLOWED"),
        ([[True, 0]], [[0, 1]], "BOOL_NOT_ALLOWED"),
        ([[1, 0]], [["not_a_fraction", 1]], "INVALID_RATIONAL"),
        ([["1/0"]], [[1]], "INVALID_RATIONAL"),
        (123, [[1]], "INVALID_VECTOR_FAMILY"),
        ([123], [[1]], "INVALID_VECTOR_FAMILY"),
        ([[1]], 123, "INVALID_VECTOR_FAMILY"),
        (["1"], [[1]], "INVALID_VECTOR_FAMILY"),
    ]:
        bad = gram_schur_from_vectors(p_vecs, c_vecs)  # type: ignore[arg-type]
        assert bad.is_err() and bad.is_refusal()
        assert bad.error.code == code


@pytest.mark.parametrize(
    ("bad_gram", "bad_p", "code"),
    [
        ([["1/0"]], 0, "INVALID_RATIONAL"),
        (123, 0, "INVALID_GRAM"),
        ([123], 0, "INVALID_GRAM"),
        ("ab", 0, "INVALID_GRAM"),
        (["1"], 0, "INVALID_GRAM"),
    ],
)
def test_gram_schur_report_refuses_zero_div_and_hostile_containers(
    bad_gram: object, bad_p: object, code: str
) -> None:
    res = gram_schur_report(bad_gram, bad_p)  # type: ignore[arg-type]
    assert res.is_err() and res.is_refusal()
    assert res.error.code == code

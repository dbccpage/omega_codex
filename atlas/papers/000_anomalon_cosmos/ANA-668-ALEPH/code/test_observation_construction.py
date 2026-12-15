"""Checks for the observation/construction witness and the capped decision procedure."""

from __future__ import annotations

import observation_construction as oc


U = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
V = ((2, 0, 0), (0, 2, 0), (0, 0, 2))
PAIR = ((1, 1, 0), (1, 0, 1))
UNIT = (0, 1, 0)
BUILT = (1, 0, 0)


def test_u_and_v_share_both_readouts() -> None:
    assert oc.rational_span_equal(U, V)
    assert oc.union_closure(U) == oc.union_closure(V) == frozenset(range(8))


def test_unit_is_constructible_from_u_and_not_from_v() -> None:
    admitted = oc.decide_membership(U, UNIT)
    refused = oc.decide_membership(V, UNIT)
    assert admitted.member
    assert admitted.expression == "g1:010"
    assert not refused.member
    assert UNIT not in refused.closed_set
    assert len(refused.closed_set) <= refused.state_bound == 12
    assert all(vector[0] <= 1 and vector[1] <= 2 and vector[2] <= 1 for vector in refused.closed_set)


def test_v_stays_on_one_parity() -> None:
    def same(vector: tuple[int, int, int]) -> bool:
        return vector[0] % 2 == vector[1] % 2 == vector[2] % 2

    assert all(same(vector) for vector in ( (0, 0, 0), (1, 1, 1), *V ))
    assert not same(UNIT)


def test_product_builds_a_test_the_readings_do_not_recover() -> None:
    built = oc.decide_membership(PAIR, BUILT)
    assert built.member
    assert built.expression == "(g0:110 ⊙ g1:101)"
    left = (1, 0, 0)
    right = (0, 1, 1)
    assert oc.numerical_answers(PAIR, left) == oc.numerical_answers(PAIR, right) == (1, 1)
    assert oc.existence_answers(PAIR, left) == oc.existence_answers(PAIR, right) == (1, 1)
    assert oc.numerical_answers((BUILT,), left) != oc.numerical_answers((BUILT,), right)
    assert oc.existence_answers((BUILT,), left) != oc.existence_answers((BUILT,), right)


def test_hidden_bit_changes_counts_and_preserves_the_kernel() -> None:
    visible = oc.visible_equality_counts(0)
    hidden = oc.visible_equality_counts(1)
    assert visible == (1, 0, 0, 1)
    assert hidden == (2, 0, 0, 2)
    assert visible != hidden
    assert oc.scaled_kernel_agrees(visible, 2)
    assert oc.kernel_of_values(visible) == oc.kernel_of_values(hidden)
    assert tuple(int(count > 0) for count in visible) == tuple(int(count > 0) for count in hidden)


def test_round5_receipt() -> None:
    receipt = oc.round5_regression()
    assert receipt == {
        "families": 128,
        "ordered_family_comparisons_per_readout": 16384,
        "box": 125,
        "constructive_counts": {"W": 55, "U": 125, "V": 35},
    }

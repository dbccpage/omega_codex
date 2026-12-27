"""Checks for the observation/construction witness and the capped decision procedure.

Split from docs/observation_construction.py (PR #1509 final repair): the
six test_* functions were concatenated into the module file, whose mid-file
__future__ import made it unparseable as committed. AuthorityEffect: None.
Run: python3 -m pytest docs/test_observation_construction.py
(or execute the test_* functions directly; no pytest fixtures are used).
"""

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


def test_degenerate_empty_and_zero_rref() -> None:
    # Empty family and zero rows: span is trivial, RREF production
    # drops zero rows. Production only; not a uniqueness proof.
    assert oc.rational_span_equal((), ())
    assert oc.rational_span_equal(((0, 0),), ())
    assert oc.rational_span_equal(((0, 0), (1, 0)), ((2, 0),))
    assert not oc.rational_span_equal(((1, 0),), ((0, 1),))


def test_degenerate_empty_width_membership() -> None:
    # Width 0: the only vector is (), built by either constant.
    decision = oc.decide_membership((), ())
    assert decision.member
    assert decision.state_bound == 1


def test_degenerate_constant_readouts() -> None:
    # Constant families separate nothing on any points.
    points = ((0, 0), (1, 2), (3, 0))
    assert oc.same_kernel(oc.numerical_answers, ((0, 0),), (), points)
    assert oc.same_kernel(oc.existence_answers, ((0, 0),), (), points)
    assert oc.union_closure(()) == frozenset({0})
    assert oc.union_closure(((0, 0),)) == frozenset({0})

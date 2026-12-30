"""Exact checks on what observational and interventional reports leave open."""
import sys
from fractions import Fraction as Q
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import causal_report_pairs as m

HALF = Q(1, 2)


def test_direction_pair():
    assert m.DIRECTION.is_witness()
    assert m.observational_report(m.A_TO_B) == {(0, 0): HALF, (1, 1): HALF}
    assert m.intervention_target(m.A_TO_B) == {(0,): 1}
    assert m.intervention_target(m.B_TO_A) == {(0,): HALF, (1,): HALF}
    assert m.DIRECTION.separating() == ("which variable reads the other", "table of (A,B) after setting A")


def test_background_pair():
    assert m.BACKGROUND.is_witness()
    assert m.counterfactual_target(m.Y_IS_U) == {0: 1}
    assert m.counterfactual_target(m.Y_IS_XOR) == {1: 1}
    observed = m.two_rung_report(m.Y_IS_U)["observed"]
    assert observed == {(x, y): Q(1, 4) for x in (0, 1) for y in (0, 1)}


def test_only_information_joining_background_and_outcome_separates_the_background_pair():
    # (U,Y) separates: Y equals U in one model and is independent of it in the other.
    assert m.BACKGROUND.separating() == (
        "joint table of (X,U,Y)", "Y as a function of (X,U)", "table of (U,Y)")


def test_a_pair_with_the_same_mechanism_is_not_a_witness():
    same = m.Pair(m.Y_IS_U, m.Y_IS_U, m.two_rung_report, m.counterfactual_target, {})
    assert not same.is_witness()


def test_a_report_that_already_contains_the_intervention_is_not_a_witness():
    richer = m.Pair(m.A_TO_B, m.B_TO_A, lambda x: m.table(x, ("A", "B"), {"A": 0}), m.intervention_target, {})
    assert not richer.is_witness()


def test_zero_probability_evidence_is_refused():
    with pytest.raises(ValueError):
        m.counterfactual(m.A_TO_B, "B", {"A": 1}, {"A": 0, "B": 1})

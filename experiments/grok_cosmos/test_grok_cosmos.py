"""Pytest for the shipped grok cosmos module. Imports it. Does not reimplement it."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import grok_cosmos


def test_primary_is_stable_and_matches_the_module():
    first = grok_cosmos.primary()
    second = grok_cosmos.primary()
    assert first == second

    assert first["g14_example"] is grok_cosmos.covering(4, 3, 2, 12)
    assert first["g14_example"] is True

    assert first["g03_false_ne_true"] is True

    assert first["g21_chsh"] == grok_cosmos.chsh(1, 1, 1, -1)
    assert first["g21_chsh"] == 4

    left, right, holds = grok_cosmos.g22_sides()
    assert first["g22_left"] == left
    assert first["g22_right"] == right
    assert first["g22_holds"] is holds
    assert (left, right, holds) == (196, 200, True)


def test_thrown_out_ceiling_fails():
    assert grok_cosmos.refused_ceiling(100, 0, 1, 1) is False
    assert grok_cosmos.primary()["refused_ceiling_n100"] is False


def test_thrown_out_g06_sheets_do_not_agree():
    assert grok_cosmos.left_counts_false_against_true_as_zero() is True
    assert grok_cosmos.ineq_counts_false_against_true_as_zero() is False
    assert grok_cosmos.sheets_agree() is False
    result = grok_cosmos.primary()
    assert result["g06_left_false_true_is_zero"] is True
    assert result["g06_ineq_false_true_is_zero"] is False
    assert result["g06_sheets_agree"] is False


def test_thrown_out_identification_fails():
    assert grok_cosmos.same_comparison() is False
    assert grok_cosmos.g22_sides()[:2] != grok_cosmos.g23_sides()
    assert grok_cosmos.primary()["g23_same_as_g22"] is False

"""Checks for the compressed cosmos module. Imports it. Does not reimplement it."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import cosmos


def test_primary_is_stable_and_matches_the_module():
    first = cosmos.primary()
    second = cosmos.primary()
    assert first == second

    assert first["g14_example"] is cosmos.covering(4, 3, 2, 12)
    assert first["g14_example"] is True

    assert first["g03_false_ne_true"] is True

    assert first["g21_chsh"] == cosmos.chsh(1, 1, 1, -1)
    assert first["g21_chsh"] == 4

    left, right, holds = cosmos.g22_sides()
    assert first["g22_left"] == left
    assert first["g22_right"] == right
    assert first["g22_holds"] is holds
    assert (left, right, holds) == (196, 200, True)


def test_thrown_out_ceiling_fails():
    assert cosmos.refused_ceiling(100, 0, 1, 1) is False
    assert cosmos.primary()["refused_ceiling_n100"] is False


def test_thrown_out_g06_sheets_do_not_agree():
    assert cosmos.left_counts_false_against_true_as_zero() is True
    assert cosmos.ineq_counts_false_against_true_as_zero() is False
    assert cosmos.sheets_agree() is False
    result = cosmos.primary()
    assert result["g06_left_false_true_is_zero"] is True
    assert result["g06_ineq_false_true_is_zero"] is False
    assert result["g06_sheets_agree"] is False


def test_thrown_out_identification_fails():
    assert cosmos.same_comparison() is False
    assert cosmos.g22_sides()[:2] != cosmos.g23_sides()
    assert cosmos.primary()["g23_same_as_g22"] is False


def test_g39_records_differ():
    assert cosmos.g39_prose_record() == (2, 4, 6, 1, 0)
    assert cosmos.g39_code_record() == (2, 3, 4, 5, 6)
    assert cosmos.g39_records_agree() is False
    assert cosmos.primary()["g39_records_agree"] is False
    assert len(set(cosmos.g39_code_record())) == 5


if __name__ == "__main__":
    test_primary_is_stable_and_matches_the_module()
    test_thrown_out_ceiling_fails()
    test_thrown_out_g06_sheets_do_not_agree()
    test_thrown_out_identification_fails()
    test_g39_records_differ()
    print("ok")

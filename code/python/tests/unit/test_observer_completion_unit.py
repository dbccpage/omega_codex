"""Unit tests for wdp.observer_completion: sharp dimension formula and fiber decoders."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.observer_completion import (
    is_fiber_constant,
    multiset_vs_final_state_loss_witness,
    sharp_observer_completion_dim,
    verify_realizable_observation_8state,
)


def test_sharp_completion_dim_identity():
    # Ambient space Q^3
    # R spanned by (1, 0, 0) and (0, 1, 0)
    R = [
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
    ]
    # B1 spanned by (0, 1, 0) and (0, 0, 1)
    # Intersection R cap B1 is spanned by (0, 1, 0), so dim(R cap B1) = 1
    B1 = [
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
    ]
    # Observation operator O0 projects onto coordinate 0: O0 = [[1, 0, 0]]
    # (0, 1, 0) is in ker O0, so (R cap B1) subset ker O0 -> dim(R cap B1 cap ker O0) = 1
    # Thus completion_dim = 1 - 1 = 0
    O0 = [[Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]]

    report = sharp_observer_completion_dim(R, B1, O0)
    assert report.dim_r_inter_b1 == 1
    assert report.dim_r_inter_b1_inter_ker_o0 == 1
    assert report.completion_dim == 0


def test_sharp_completion_dim_positive_gap():
    # R spanned by (1, 1, 0)
    R = [[Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)]]
    # B1 spanned by (1, 1, 0)
    B1 = [[Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)]]
    # O0 measures (1, 0, 0): O0 * (1, 1, 0) = 1 != 0 (not in kernel!)
    O0 = [[Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]]

    report = sharp_observer_completion_dim(R, B1, O0)
    assert report.dim_r_inter_b1 == 1
    assert report.dim_r_inter_b1_inter_ker_o0 == 0
    assert report.completion_dim == 1


def test_realizable_observation_8state_ordering():
    res = verify_realizable_observation_8state()
    assert res["ordering_holds"] is True
    assert res["c_realizable"] == Fraction(15, 4)
    assert res["c_baseline"] == Fraction(4, 1)
    assert res["c_unrealizable"] == Fraction(6, 1)


def test_is_fiber_constant():
    # Reports map state -> report
    report_map = {"s1": "repA", "s2": "repA", "s3": "repB"}

    # Constant on fibers
    valid_decisions = {"s1": "decide_0", "s2": "decide_0", "s3": "decide_1"}
    assert is_fiber_constant(report_map, valid_decisions) is True

    # Inconsistent on fiber of repA
    invalid_decisions = {"s1": "decide_0", "s2": "decide_1", "s3": "decide_1"}
    assert is_fiber_constant(report_map, invalid_decisions) is False


def test_multiset_vs_final_state_loss():
    witness = multiset_vs_final_state_loss_witness()
    assert witness["multiset_loses_final_state"] is True
    assert witness["final_state_loses_counts"] is True

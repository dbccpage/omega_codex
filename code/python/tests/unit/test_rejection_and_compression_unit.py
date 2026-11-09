"""Unit tests for wdp.rejection_and_compression: rule reuse, horizon collision, and stuttered adequacy."""

from __future__ import annotations

import pytest

from wdp.rejection_and_compression import (
    detect_sharp_horizon_collision,
    evaluate_rejection_rule_reuse,
    reconstruct_clipped_signed_counts,
    verify_9element_carrier_bijection,
    verify_stuttered_process_not_state_minimal,
)


def test_verify_9element_carrier_bijection():
    # Valid permutation on 9 elements
    bij = {f"e{i}": f"e{(i + 1) % 9}" for i in range(9)}
    assert verify_9element_carrier_bijection(bij) is True

    # Too few elements
    small_map = {f"e{i}": f"e{i}" for i in range(8)}
    assert verify_9element_carrier_bijection(small_map) is False

    # Not injective
    non_inj = {f"e{i}": "e0" for i in range(9)}
    assert verify_9element_carrier_bijection(non_inj) is False


def test_rejection_rule_reuse():
    # Matching distribution
    task1 = {"accepted": ["a", "b"], "rejected": ["x", "y"]}
    task2 = {"accepted": ["a", "b"], "rejected": ["x", "y"]}
    res = evaluate_rejection_rule_reuse(task1, task2)
    assert res["is_sound"] is True
    assert res["is_complete"] is True
    assert res["is_trapped"] is False

    # Distribution shift where "x" is now accepted
    task3_shift = {"accepted": ["a", "x"], "rejected": ["b", "y"]}
    res_shift = evaluate_rejection_rule_reuse(task1, task3_shift)
    assert res_shift["is_sound"] is False
    assert "x" in res_shift["false_rejections"]
    assert res_shift["is_trapped"] is True


def test_clipped_signed_counts_and_collision():
    # Horizon h = 2
    history = [1, 1, 1, -1, -1]
    # Running sum: 1, 2, 3(clipped to 2), 1, 0
    clipped = reconstruct_clipped_signed_counts(history, 2)
    assert clipped == (1, 2, 2, 1, 0)

    # Sharp collision at T = 2h + 1
    col = detect_sharp_horizon_collision(h=2)
    assert col["collision_horizon"] == 5
    assert col["caps_collide"] is True
    assert col["distinct_counts"] is True


def test_stuttered_process_refused():
    assert verify_stuttered_process_not_state_minimal() is True

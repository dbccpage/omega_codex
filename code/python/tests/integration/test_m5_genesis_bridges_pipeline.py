"""Integration test for Genesis Bridges pipeline (Wave 4).

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from fractions import Fraction
import pytest

from wdp.genesis_bridges import (
    VacuumState,
    ProposalAdmissionGuard,
    deterministic_replay,
    scale_factor_difference,
    root_gauge_normalize,
    evaluate_future_horizon_compression,
)


def test_genesis_bridges_multi_stage_pipeline():
    # 1. Vacuum initialization
    vac = VacuumState()
    assert vac.mark == "<>"

    # 2. Proposal Guard & Append-fold Replay
    guard = ProposalAdmissionGuard(["RULE_INSCRIBE", "RULE_EXTEND"])
    p1 = {"rule": "RULE_INSCRIBE", "op": "INSCRIBE", "val": "v0"}
    p2 = {"rule": "RULE_EXTEND", "op": "INSCRIBE", "val": "v1"}

    assert guard.evaluate_proposal(p1).is_ok
    assert guard.evaluate_proposal(p2).is_ok

    replay_res = deterministic_replay([p1, p2])
    assert replay_res.is_ok
    assert replay_res.value.final_mark == "<>:v0:v1"

    # 3. Scale factor difference operator
    f = (0, 10, 25)
    diff_res = scale_factor_difference(f, [1, 2], [0, 1])
    assert diff_res.is_ok
    assert diff_res.value == (Fraction(10, 1), Fraction(15, 1))

    # 4. Root gauge normalization on cycle excess
    excess_table = [
        [0, 10, 25],
        [-10, 0, 15],
        [-25, -15, 0],
    ]
    norm_res = root_gauge_normalize(excess_table)
    assert norm_res.is_ok
    assert all(all(v == 0 for v in row) for row in norm_res.value)

    # 5. Future horizon compression
    comp_res = evaluate_future_horizon_compression([3, 1], h=2)
    assert comp_res.is_ok
    assert comp_res.value.is_reconstructed is True
    assert comp_res.value.reconstructed_counts == (3, 1)

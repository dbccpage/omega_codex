"""E2E test: Inscription -> Scale Factor -> Difference Boundary -> Obstruction Quotient.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from fractions import Fraction
import pytest

from wdp.genesis_bridges import (
    VacuumState,
    deterministic_replay,
    scale_factor_difference,
    classify_all_1024_packets,
    evaluate_future_horizon_compression,
    verify_horizon_collision_at_2h_plus_1,
)
from wdp.standalone_calculi import solve_exact_primal_dual_lp


def test_e2e_genesis_to_wdp_boundary_pipeline():
    # 1. Initial Inscription
    events = [
        {"op": "INSCRIBE", "val": "mark0"},
        {"op": "INSCRIBE", "val": "mark1"},
        {"op": "INSCRIBE", "val": "mark2"},
    ]
    replay_res = deterministic_replay(events)
    assert replay_res.is_ok

    # 2. Scale factor transition S(0) -> S(1)
    f = (10, 20, 35)
    diff_res = scale_factor_difference(f, [1, 2], [0, 1])
    assert diff_res.is_ok
    assert diff_res.value == (Fraction(10, 1), Fraction(15, 1))

    # 3. Distinction retention census
    census_res = classify_all_1024_packets()
    assert census_res.is_ok
    assert census_res.value.distinction_retaining_count == 16

    # 4. Observer horizon retention threshold
    comp_res = evaluate_future_horizon_compression([1, 1], h=1)
    assert comp_res.is_ok
    assert comp_res.value.is_reconstructed is True

    coll_res = verify_horizon_collision_at_2h_plus_1(h=1)
    assert coll_res.is_ok
    assert coll_res.value.collided is True

    # 5. Dual LP boundary quotient
    # min x1 + x2 s.t. x1 - x2 = 0, x1 >= 0
    c = [1, 1]
    A = [[1, 1]]
    b = [2]
    lp_res = solve_exact_primal_dual_lp(c, A, b)
    assert lp_res.is_ok
    assert lp_res.value.duality_gap_zero is True

"""Unit tests for Genesis Bridges (Wave 4).

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from fractions import Fraction
import pytest

from wdp.core import RefusalCode
from wdp.genesis_bridges import (
    VacuumState,
    ProposalAdmissionGuard,
    deterministic_replay,
    scale_factor_difference,
    verify_arity_cost_uniqueness,
    RetentionPacket,
    evaluate_retention_conditions,
    classify_all_1024_packets,
    root_gauge_normalize,
    verify_marked_transport,
    CausalSwapSystem,
    verify_swap_diamond,
    compute_sharp_completion_dimensions,
    evaluate_future_horizon_compression,
    verify_horizon_collision_at_2h_plus_1,
)


def test_vacuum_inertia_and_replay():
    # Null vacuum state
    vac = VacuumState()
    assert vac.mark == "<>"
    assert vac.carrier_size == 0

    # Deterministic replay with two inscribe steps
    events = [{"op": "INSCRIBE", "val": "A"}, {"op": "INSCRIBE", "val": "B"}]
    res = deterministic_replay(events)
    assert res.is_ok
    state = res.value
    assert state.final_mark == "<>:A:B"
    assert state.event_count == 2


def test_proposal_guard_refusal():
    guard = ProposalAdmissionGuard(["RULE_INSCRIBE"])
    # Admitted rule
    res_ok = guard.evaluate_proposal({"rule": "RULE_INSCRIBE", "data": 1})
    assert res_ok.is_ok

    # Unadmitted rule
    res_ref = guard.evaluate_proposal({"rule": "RULE_UNADMITTED", "data": 2})
    assert not res_ref.is_ok
    assert res_ref.code == RefusalCode.NO_RULE


def test_scale_factor_difference():
    # f = (1, 2, 3), iota = (1, 2), sigma = (0, 1) -> (f[1]-f[0], f[2]-f[1]) = (1, 1)
    f = (1, 2, 3)
    res = scale_factor_difference(f, [1, 2], [0, 1])
    assert res.is_ok
    assert res.value == (Fraction(1, 1), Fraction(1, 1))


def test_arity_cost_uniqueness():
    # Strictly increasing cost function phi(k) = k^2
    phi = lambda k: k * k
    res = verify_arity_cost_uniqueness(phi, max_k=4)
    assert res.is_ok
    rep = res.value
    assert rep.is_unique is True
    assert rep.selected_class == "UNARY_MARK_(2,1)"


def test_retention_packet_census():
    res = classify_all_1024_packets()
    assert res.is_ok
    census = res.value
    assert census.total_packets == 1024
    assert census.distinction_retaining_count == 16
    assert census.symmetric_count == 4


def test_root_gauge_normalization():
    # Table where edges are differences of potentials (0, 2, 5)
    # table[i][j] = phi[j] - phi[i]
    table = [
        [0, 2, 5],
        [-2, 0, 3],
        [-5, -3, 0],
    ]
    res = root_gauge_normalize(table)
    assert res.is_ok
    # All entries normalized relative to root 0 become identical zero excess
    norm_table = res.value
    assert all(all(val == 0 for val in row) for row in norm_table)


def test_causal_poset_swap_diamond():
    # Zero curl swap diamond
    receipt = {
        "p_uv1": Fraction(1, 2),
        "p_v1w": Fraction(1, 3),
        "p_uv2": Fraction(1, 3),
        "p_v2w": Fraction(1, 2),
    }
    res = verify_swap_diamond(receipt)
    assert res.is_ok
    assert res.value is True


def test_horizon_compression_and_collision():
    # T = 2h: counts (2, 2), h = 2 -> total = 4 <= 2h -> reconstructible
    res_comp = evaluate_future_horizon_compression([2, 2], h=2)
    assert res_comp.is_ok
    assert res_comp.value.is_reconstructed is True

    # Collision at 2h + 1
    res_coll = verify_horizon_collision_at_2h_plus_1(h=2)
    assert res_coll.is_ok
    assert res_coll.value.collided is True
    assert res_coll.value.t_boundary == 5


def test_causal_poset_incomparability_reflexivity():
    """Bug 3C: An element is never incomparable to itself (e <= e)."""
    sys_poset = CausalSwapSystem(
        events=("e1", "e2"),
        precedences=(("e1", "e2"),),
    )
    assert sys_poset.is_incomparable("e1", "e1") is False
    assert sys_poset.is_incomparable("e2", "e2") is False


def test_causal_poset_incomparability_transitivity():
    """Bug 3A & 3B: Transitive precedence chains e1 < e2 < e3 < e4 must be comparable."""
    sys_chain = CausalSwapSystem(
        events=("e1", "e2", "e3", "e4"),
        precedences=(("e1", "e2"), ("e2", "e3"), ("e3", "e4")),
    )
    # Direct edges
    assert sys_chain.is_incomparable("e1", "e2") is False
    assert sys_chain.is_incomparable("e2", "e3") is False
    # Transitive leaps
    assert sys_chain.is_incomparable("e1", "e3") is False
    assert sys_chain.is_incomparable("e1", "e4") is False
    assert sys_chain.is_incomparable("e2", "e4") is False
    # Symmetric reachability check
    assert sys_chain.is_incomparable("e3", "e1") is False
    assert sys_chain.is_incomparable("e4", "e1") is False


def test_causal_poset_diamond_and_disjoint_incomparability():
    """Verify true incomparability on diamond wings and disjoint components."""
    # Diamond: u -> v1 -> w and u -> v2 -> w
    sys_diamond = CausalSwapSystem(
        events=("u", "v1", "v2", "w"),
        precedences=(("u", "v1"), ("v1", "w"), ("u", "v2"), ("v2", "w")),
    )
    assert sys_diamond.is_incomparable("u", "w") is False
    assert sys_diamond.is_incomparable("v1", "v2") is True
    assert sys_diamond.is_incomparable("v2", "v1") is True

    # Disjoint subgraphs: a -> b and c -> d
    sys_disjoint = CausalSwapSystem(
        events=("a", "b", "c", "d"),
        precedences=(("a", "b"), ("c", "d")),
    )
    assert sys_disjoint.is_incomparable("a", "c") is True
    assert sys_disjoint.is_incomparable("b", "d") is True
    assert sys_disjoint.is_incomparable("a", "d") is True

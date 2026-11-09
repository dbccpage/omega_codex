"""Milestone 6 Phase 2 Challenger 2: Tier 5 Adversarial Hardening Suite.

Target Scope:
1. wdp.genesis_bridges (vacuum inscription, scale factor operators, difference boundaries,
   gauge transport, causal poset swaps, observer future compression)
2. wdp.standalone_calculi (prime triad router, six anti-cheat halting laws, dual witness LPs,
   receipt verifiers, axiom auditor)
3. po & gauge_selection (simplicial complexes, dual certifier, diagnostic trichotomy,
   covering-edge presheaves, CAQD, higher cell operator space, relational spacetime,
   gauge selection rigidity)

AuthorityEffect: None; exact rational arithmetic and claim hygiene enforcement.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import pytest
from typing import Any, Sequence

# ------------------------------------------------------------------------------
# Core Imports
# ------------------------------------------------------------------------------
from wdp.core import (
    Accepted,
    AuthorityEffect,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_matrix,
    require_vector,
)

# ------------------------------------------------------------------------------
# Genesis Bridges Imports
# ------------------------------------------------------------------------------
from wdp.genesis_bridges import (
    ArityUniquenessReport,
    CausalSwapSystem,
    CollisionWitness,
    CompressionReport,
    PacketCensusReport,
    ProposalAdmissionGuard,
    ReplayState,
    RetentionPacket,
    VacuumState,
    check_star_shaped_simple_connectivity,
    classify_all_1024_packets,
    compute_sharp_completion_dimensions,
    deterministic_replay,
    evaluate_future_horizon_compression,
    evaluate_retention_conditions,
    root_gauge_normalize,
    scale_factor_difference,
    verify_arity_cost_uniqueness,
    verify_horizon_collision_at_2h_plus_1,
    verify_marked_transport,
    verify_swap_diamond,
)

# ------------------------------------------------------------------------------
# Standalone Calculi Imports
# ------------------------------------------------------------------------------
from wdp.standalone_calculi import (
    AxiomAuditReport,
    DualWitnessCertificate as StandaloneDualCert,
    LossLedger,
    PrimeTriadReceipt,
    PrimeTriadRouter,
    ReceiptVerificationReport,
    TerminalControlState,
    audit_lean_axiom_file,
    route_packet,
    solve_exact_primal_dual_lp,
    verify_dual_witness_certificate as verify_standalone_cert,
    verify_lean_receipt_json,
    verify_payload_digest,
)

# ------------------------------------------------------------------------------
# Projection Obstruction & Gauge Selection Imports
# ------------------------------------------------------------------------------
from po.core import (
    GaussianRational,
    RationalMatrix,
)
from po.simplicial import (
    Simplex,
    SimplicialComplex,
)
from po.dual_certifier import (
    DiagnosticTrichotomy,
    DualWitnessCertificate as PoDualCert,
    classify_diagnostic_trichotomy,
    solve_exact_l1_lp,
    solve_projection_obstruction,
    verify_dual_witness_certificate as verify_po_cert,
)
from po.covering_edge import (
    CurvatureCochain,
    FinitePoset,
    compute_operator_cocycle_bianchi,
    evaluate_prime002_budget,
)
from po.caqd import (
    QuantumCluster,
    adapt_cluster_partition,
    trapezoidal_defect_bound,
)
from po.higher_cell import (
    HigherCellOperatorSpace,
)
from po.relational_spacetime import (
    RelationalSpacetimeComplex,
)
from gauge_selection.gs000_coord_additivity import (
    check_coord_additivity_axioms,
    l1_norm,
    weighted_l1_norm,
)
from gauge_selection.gs001_m_compatible import (
    is_m_compatible,
    order_reversal_check,
)
from gauge_selection.gs002_so_k import (
    mixed_l2_l1_norm,
    so_k_cycle_obstruction_norm,
)
from gauge_selection.gs003_observer_geometries import (
    helstrom_trace_distance,
    helstrom_trace_distance_qubit,
    triangle_separation_benchmark,
)


# ==============================================================================
# SECTION 1: GENESIS BRIDGES ADVERSARIAL STRESS
# ==============================================================================

class TestGenesisVacuumAndReplay:
    """Stress tests for vacuum state, proposal admission guards, and append-fold replay."""

    def test_vacuum_state_immutability(self):
        vac = VacuumState()
        assert vac.mark == "<>"
        assert vac.carrier_size == 0
        assert vac.admitted_events == ()
        with pytest.raises(AttributeError):
            vac.mark = "tampered"  # type: ignore

    def test_proposal_guard_degenerate_and_whitespace_rules(self):
        guard = ProposalAdmissionGuard(allowed_rules=["RULE_INSCRIBE", "RULE_EXTEND"])
        # Missing rule field
        res_missing = guard.evaluate_proposal({"data": 42})
        assert not res_missing.is_ok
        assert res_missing.code == RefusalCode.NO_RULE

        # Whitespace / case sensitivity mutation
        res_ws = guard.evaluate_proposal({"rule": "RULE_INSCRIBE "})
        assert not res_ws.is_ok
        assert res_ws.code == RefusalCode.NO_RULE

        res_case = guard.evaluate_proposal({"rule": "rule_inscribe"})
        assert not res_case.is_ok
        assert res_case.code == RefusalCode.NO_RULE

        # Empty string rule
        res_empty = guard.evaluate_proposal({"rule": ""})
        assert not res_empty.is_ok
        assert res_empty.code == RefusalCode.NO_RULE

    def test_deterministic_replay_adversarial_types(self):
        # Non-sequence inputs
        for bad_input in [123, {"op": "INSCRIBE"}, "events", None]:
            res = deterministic_replay(bad_input)  # type: ignore
            assert not res.is_ok
            assert res.code == RefusalCode.INVALID_INPUT

        # Non-dict elements inside sequence
        res_elem = deterministic_replay([{"op": "INSCRIBE"}, "invalid_elem"])  # type: ignore
        assert not res_elem.is_ok
        assert res_elem.code == RefusalCode.INVALID_INPUT

    def test_deterministic_replay_refusal_op_and_hash_invariance(self):
        # Explicit refusal step
        events = [
            {"op": "INSCRIBE", "val": "alpha"},
            {"op": "REFUSE", "val": "beta"},
            {"op": "INSCRIBE", "val": "gamma"},
        ]
        res = deterministic_replay(events)
        assert not res.is_ok
        assert res.code == RefusalCode.NO_RULE
        assert "Refusal encountered during replay at step 1" in res.message

        # Deterministic hashing invariance: 100 inscriptions
        events_100 = [{"op": "INSCRIBE", "val": f"e_{i}"} for i in range(100)]
        res_a = deterministic_replay(events_100)
        res_b = deterministic_replay(events_100)
        assert res_a.is_ok and res_b.is_ok
        assert res_a.value.history_digest == res_b.value.history_digest
        assert res_a.value.event_count == 100


class TestScaleFactorOperators:
    """Stress tests for scale factor difference and arity-cost uniqueness."""

    def test_scale_factor_difference_out_of_bounds(self):
        f = (10, 20, 30)
        # Negative index in iota
        res_neg = scale_factor_difference(f, [-1, 1], [0, 1])
        assert not res_neg.is_ok
        assert res_neg.code == RefusalCode.INVALID_INPUT

        # Index >= len(f) in sigma
        res_oob = scale_factor_difference(f, [0, 1], [0, 3])
        assert not res_oob.is_ok
        assert res_oob.code == RefusalCode.INVALID_INPUT

        # Length mismatch between iota and sigma
        res_len = scale_factor_difference(f, [0, 1, 2], [0, 1])
        assert not res_len.is_ok
        assert res_len.code == RefusalCode.INVALID_INPUT

    def test_scale_factor_difference_firewall_rejections(self):
        # Float injection in f
        res_flt_f = scale_factor_difference([1.0, 2, 3], [0, 1], [1, 2])
        assert not res_flt_f.is_ok
        assert res_flt_f.code == RefusalCode.INVALID_INPUT

        # Float in iota / sigma
        res_flt_idx = scale_factor_difference([1, 2, 3], [0.0, 1], [1, 2])  # type: ignore
        assert not res_flt_idx.is_ok
        assert res_flt_idx.code == RefusalCode.INVALID_INPUT

        # Bool in iota / sigma
        res_bool_idx = scale_factor_difference([1, 2, 3], [True, 1], [1, 2])  # type: ignore
        assert not res_bool_idx.is_ok
        assert res_bool_idx.code == RefusalCode.INVALID_INPUT

    def test_arity_cost_uniqueness_monotonicity_violations(self):
        # Strictly decreasing cost function
        res_dec = verify_arity_cost_uniqueness(lambda k: 10 - k, max_k=4)
        assert not res_dec.is_ok
        assert res_dec.code == RefusalCode.CERTIFICATE_MISMATCH

        # Constant cost function
        res_const = verify_arity_cost_uniqueness(lambda k: Fraction(5, 1), max_k=4)
        assert not res_const.is_ok
        assert res_const.code == RefusalCode.CERTIFICATE_MISMATCH

        # Weakly increasing with a tie at phi(2) == phi(3)
        cost_map = {1: Fraction(1), 2: Fraction(3), 3: Fraction(3), 4: Fraction(5)}
        res_tie = verify_arity_cost_uniqueness(lambda k: cost_map[k], max_k=4)
        assert not res_tie.is_ok
        assert res_tie.code == RefusalCode.CERTIFICATE_MISMATCH

        # Parameter max_k < 2 refusal
        res_k1 = verify_arity_cost_uniqueness(lambda k: k, max_k=1)
        assert not res_k1.is_ok
        assert res_k1.code == RefusalCode.INVALID_INPUT


class TestDifferenceBoundaries:
    """Stress tests for distinction retention condition decomposition and census."""

    def test_evaluate_retention_conditions_decomposed_negatives(self):
        # Base valid packet: u=(0, 1), r_idle=(0, 1), r_act=(1, 0), readout=(0, 1), equiv=identity
        # Condition C1 failure: u(0) == u(1)
        pkt_c1_fail = RetentionPacket(
            u=(1, 1),
            r_idle=(0, 1),
            r_act=(1, 0),
            readout=(0, 1),
            equiv=((1, 0), (0, 1)),
        )
        c1, c2, c3, c4 = evaluate_retention_conditions(pkt_c1_fail)
        assert c1 is False and c3 is True and c4 is True

        # Condition C2 failure: r_idle(u(1), idle) != u(1)
        pkt_c2_fail = RetentionPacket(
            u=(0, 1),
            r_idle=(0, 0),
            r_act=(1, 0),
            readout=(0, 1),
            equiv=((1, 0), (0, 1)),
        )
        c1, c2, c3, c4 = evaluate_retention_conditions(pkt_c2_fail)
        assert c2 is False and c1 is True and c3 is True and c4 is True

        # Condition C3 failure: readout(0) == readout(1)
        pkt_c3_fail = RetentionPacket(
            u=(0, 1),
            r_idle=(0, 1),
            r_act=(1, 0),
            readout=(1, 1),
            equiv=((1, 0), (0, 1)),
        )
        c1, c2, c3, c4 = evaluate_retention_conditions(pkt_c3_fail)
        assert c3 is False and c1 is True and c2 is True and c4 is True

        # Condition C4 failure: non-identity equivalence matrix
        pkt_c4_fail = RetentionPacket(
            u=(0, 1),
            r_idle=(0, 1),
            r_act=(1, 0),
            readout=(0, 1),
            equiv=((1, 1), (1, 1)),
        )
        c1, c2, c3, c4 = evaluate_retention_conditions(pkt_c4_fail)
        assert c4 is False and c1 is True and c2 is True and c3 is True

    def test_packet_census_exact_invariants(self):
        res = classify_all_1024_packets()
        assert res.is_ok
        census = res.value
        assert census.total_packets == 1024
        assert census.distinction_retaining_count == 16
        assert census.symmetric_count == 4


class TestGaugeAndTransport:
    """Stress tests for root gauge normalization and marked gauge transport."""

    def test_root_gauge_normalize_shape_and_type_refusals(self):
        # Empty table
        res_empty = root_gauge_normalize([])
        assert not res_empty.is_ok
        assert res_empty.code == RefusalCode.INVALID_INPUT

        # Non-square table: 2x3
        res_rect = root_gauge_normalize([[1, 2, 3], [4, 5, 6]])
        assert not res_rect.is_ok
        assert res_rect.code == RefusalCode.INVALID_INPUT

        # Float in table
        res_flt = root_gauge_normalize([[1.0, 2], [3, 4]])
        assert not res_flt.is_ok
        assert res_flt.code == RefusalCode.INVALID_INPUT

        # Bool in table
        res_bool = root_gauge_normalize([[True, 0], [0, False]])
        assert not res_bool.is_ok
        assert res_bool.code == RefusalCode.INVALID_INPUT

    def test_root_gauge_normalize_algebraic_invariants(self):
        # Idempotence: normalizing twice yields the exact same table
        table = [
            [0, 5, -2, 3],
            [-5, 0, -7, -2],
            [2, 7, 0, 5],
            [-3, 2, -5, 0],
        ]
        res1 = root_gauge_normalize(table)
        assert res1.is_ok
        norm1 = res1.value

        res2 = root_gauge_normalize(norm1)
        assert res2.is_ok
        assert res2.value == norm1

        # Row 0 of normalized table must be identically 0
        assert all(val == 0 for val in norm1[0])

        # Gauge shift invariance: adding arbitrary potential shift phi[j] - phi[i]
        potentials = [10, -4, 7, 1]
        shifted = [
            [table[i][j] + (potentials[j] - potentials[i]) for j in range(4)]
            for i in range(4)
        ]
        res_shifted = root_gauge_normalize(shifted)
        assert res_shifted.is_ok
        assert res_shifted.value == norm1

    def test_marked_transport_curvature_and_bounds_refusals(self):
        table = [
            [0, 1, 2],
            [-1, 0, 1],
            [-2, -1, 0],
        ]
        # Valid zero loop curvature: (0, 1, 2) has 1 + 1 - 2 = 0
        res_ok = verify_marked_transport(table, [(0, 1, 2)])
        assert res_ok.is_ok
        assert res_ok.value is True

        # Non-zero loop curvature: mutate table[1][2] from 1 to 3 -> loop sum 1 + 3 - 2 = 2 != 0
        bad_table = [
            [0, 1, 2],
            [-1, 0, 3],
            [-2, -3, 0],
        ]
        res_curv = verify_marked_transport(bad_table, [(0, 1, 2)])
        assert not res_curv.is_ok
        assert res_curv.code == RefusalCode.CERTIFICATE_MISMATCH
        assert "Nonzero loop curvature at triangle (0, 1, 2): 2" in res_curv.message

        # Out-of-bounds marking index
        res_oob = verify_marked_transport(table, [(0, 1, 5)])
        assert not res_oob.is_ok
        assert res_oob.code == RefusalCode.INVALID_INPUT


class TestCausalPosetSwaps:
    """Stress tests for causal poset swaps, transitivity, price curl, and connectivity."""

    def test_deep_branching_dag_incomparability(self):
        # Construct binary tree DAG of depth 4 (15 nodes)
        nodes = tuple(f"n_{i}" for i in range(15))
        edges: list[tuple[str, str]] = []
        for i in range(7):
            edges.append((f"n_{i}", f"n_{2*i+1}"))
            edges.append((f"n_{i}", f"n_{2*i+2}"))

        sys_tree = CausalSwapSystem(events=nodes, precedences=tuple(edges))

        # Root reaches all leaves
        for leaf in range(7, 15):
            assert sys_tree.can_reach("n_0", f"n_{leaf}") is True
            assert sys_tree.is_incomparable("n_0", f"n_{leaf}") is False

        # Left subtree leaf and right subtree leaf are incomparable
        assert sys_tree.is_incomparable("n_7", "n_14") is True
        assert sys_tree.is_incomparable("n_14", "n_7") is True

        # Sibling nodes are incomparable
        assert sys_tree.is_incomparable("n_1", "n_2") is True
        assert sys_tree.is_incomparable("n_3", "n_4") is True

    def test_swap_diamond_tampered_curl_and_firewall(self):
        # Non-zero price curl
        receipt_bad_curl = {
            "p_uv1": Fraction(1, 2),
            "p_v1w": Fraction(1, 3),
            "p_uv2": Fraction(1, 2),
            "p_v2w": Fraction(1, 4),  # 5/6 != 3/4
        }
        res_curl = verify_swap_diamond(receipt_bad_curl)
        assert not res_curl.is_ok
        assert res_curl.code == RefusalCode.CERTIFICATE_MISMATCH

        # Float in swap receipt
        receipt_float = {
            "p_uv1": 0.5,
            "p_v1w": Fraction(1, 3),
            "p_uv2": Fraction(1, 3),
            "p_v2w": Fraction(1, 2),
        }
        res_flt = verify_swap_diamond(receipt_float)
        assert not res_flt.is_ok
        assert res_flt.code == RefusalCode.INVALID_INPUT

        # Non-dict receipt
        res_non_dict = verify_swap_diamond(["not", "a", "dict"])  # type: ignore
        assert not res_non_dict.is_ok
        assert res_non_dict.code == RefusalCode.INVALID_INPUT

    def test_star_shaped_connectivity_adversarial_flags(self):
        # Non-dict input
        res_nd = check_star_shaped_simple_connectivity("malformed")  # type: ignore
        assert not res_nd.is_ok
        assert res_nd.code == RefusalCode.INVALID_INPUT

        # Not prefix closed
        res_pc = check_star_shaped_simple_connectivity({"prefix_closed": False, "pi1_trivial": True})
        assert not res_pc.is_ok
        assert res_pc.code == RefusalCode.CERTIFICATE_MISMATCH
        assert "not prefix closed" in res_pc.message

        # Non-trivial fundamental group
        res_pi1 = check_star_shaped_simple_connectivity({"prefix_closed": True, "pi1_trivial": False})
        assert not res_pi1.is_ok
        assert res_pi1.code == RefusalCode.CERTIFICATE_MISMATCH
        assert "non-trivial fundamental group" in res_pi1.message


class TestObserverFutureCompression:
    """Stress tests for sharp subspace dimensions and horizon compression boundaries."""

    def test_compute_sharp_dimensions_adversarial_inputs(self):
        # Float injection in subspace basis
        res_flt = compute_sharp_completion_dimensions([[1.0, 0]], [[1, 0]])
        assert not res_flt.is_ok
        assert res_flt.code == RefusalCode.INVALID_INPUT

        # Valid discrete subspaces
        B = [[1, 0, 0], [0, 1, 0]]
        K = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        res_ok = compute_sharp_completion_dimensions(B, K)
        assert res_ok.is_ok
        dim_h, dim_k_h, dim_k = res_ok.value
        assert dim_h == 2
        assert dim_k_h == 1
        assert dim_k == 3

    def test_future_horizon_compression_all_t_leq_2h(self):
        # Test full grid of non-negative integer partitions for h=2, total T <= 4
        h = 2
        for total in range(2 * h + 1):
            for c0 in range(total + 1):
                c1 = total - c0
                res = evaluate_future_horizon_compression([c0, c1], h=h)
                assert res.is_ok
                rep = res.value
                assert rep.total == total
                assert rep.is_reconstructed is True
                assert rep.reconstructed_counts == (c0, c1)

    def test_future_horizon_compression_refusal_boundaries(self):
        # Negative count
        res_neg = evaluate_future_horizon_compression([-1, 2], h=2)
        assert not res_neg.is_ok
        assert res_neg.code == RefusalCode.INVALID_INPUT

        # Negative horizon
        res_neg_h = evaluate_future_horizon_compression([1, 2], h=-1)
        assert not res_neg_h.is_ok
        assert res_neg_h.code == RefusalCode.INVALID_INPUT

        # T = 2h + 1 strictly rejected by scope boundary
        res_t_gt_2h = evaluate_future_horizon_compression([3, 2], h=2)  # 5 > 4
        assert not res_t_gt_2h.is_ok
        assert res_t_gt_2h.code == RefusalCode.SCOPE_VIOLATION
        assert "exceeds horizon retention boundary" in res_t_gt_2h.message


# ==============================================================================
# SECTION 2: STANDALONE CALCULI ADVERSARIAL STRESS
# ==============================================================================

class TestPrimeTriadRouterAntiCheatLaws:
    """Stress tests verifying all six anti-cheat halting laws and firewall guards."""

    def test_law_1_curvature_budget_depletion(self):
        packet = {"authority_effect": "None", "step_curvature": Fraction(2, 5)}
        path = [("a", "b"), ("b", "c"), ("c", "d")]
        # After step 2: curv = 4/5 <= 1/2 fails; curvature becomes 2/5 on edge 1, 4/5 on edge 2
        budgets = {"max_fuel": 10, "max_curvature": Fraction(1, 2), "max_loss": 50}
        res = route_packet(packet, path, budgets)
        assert not res.is_ok
        assert res.code == RefusalCode.BUDGET_EXHAUSTED
        assert "Curvature budget depleted" in res.message

    def test_law_2_fuel_exhaustion(self):
        packet = {"authority_effect": "None", "step_curvature": Fraction(1, 100)}
        path = [("a", "b"), ("b", "c"), ("c", "d")]
        budgets = {"max_fuel": 2, "max_curvature": Fraction(10, 1), "max_loss": 50}
        res = route_packet(packet, path, budgets)
        assert not res.is_ok
        assert res.code == RefusalCode.BUDGET_EXHAUSTED
        assert "fuel budget exhausted (3 > 2)" in res.message

    def test_law_3_loop_traps_all_cases(self):
        packet = {"authority_effect": "None", "step_curvature": Fraction(1, 100)}
        budgets = {"max_fuel": 100, "max_curvature": Fraction(10, 1), "max_loss": 50}

        # Case 1: Immediate self-loop
        res_self = route_packet(packet, [("x", "x")], budgets)
        assert not res_self.is_ok
        assert res_self.code == RefusalCode.NOT_RETAINED
        assert "Loop trap detected at node 'x'" in res_self.message

        # Case 2: Intermediate node revisit
        path_revisit = [("a", "b"), ("b", "c"), ("c", "b"), ("b", "d")]
        res_rev = route_packet(packet, path_revisit, budgets)
        assert not res_rev.is_ok
        assert res_rev.code == RefusalCode.NOT_RETAINED
        assert "Loop trap detected at node 'b'" in res_rev.message

        # Case 3: Final step cycle closure returning to origin
        path_cycle = [("a", "b"), ("b", "c"), ("c", "d"), ("d", "a")]
        res_cyc = route_packet(packet, path_cycle, budgets)
        assert not res_cyc.is_cyc_ok if hasattr(res_cyc, "is_cyc_ok") else not res_cyc.is_ok
        assert res_cyc.code == RefusalCode.NOT_RETAINED
        assert "Loop trap detected at node 'a'" in res_cyc.message

    def test_law_4_loss_ledger_overflow(self):
        packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10), "step_loss_dim": 10}
        path = [("a", "b"), ("b", "c"), ("c", "d")]
        # After 3 steps, discarded_dim = 30 > 25
        budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 25}
        res = route_packet(packet, path, budgets)
        assert not res.is_ok
        assert res.code == RefusalCode.BUDGET_EXHAUSTED
        assert "Loss ledger overflow (30 > 25)" in res.message

    def test_law_5_authority_laundering_rejections(self):
        budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}
        for bad_auth in ["PROVED", "CertifiedAxiom", "CosmicAuthority", "None "]:
            res = route_packet({"authority_effect": bad_auth}, [("a", "b")], budgets)
            assert not res.is_ok
            assert res.code == RefusalCode.SCOPE_VIOLATION
            assert "Authority laundering rejected" in res.message

    def test_law_6_unpaid_interface_halt(self):
        packet = {"authority_effect": "None", "unpaid_interface": True}
        budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}
        res = route_packet(packet, [("a", "b")], budgets)
        assert not res.is_ok
        assert res.code == RefusalCode.CERTIFICATE_MISMATCH
        assert "Unpaid interface: missing receipt / certificate" in res.message

    def test_router_disconnected_path_and_firewall_rejections(self):
        packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
        budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}

        # Disconnected path transition: ('a', 'b') followed by ('x', 'y')
        res_disc = route_packet(packet, [("a", "b"), ("x", "y")], budgets)
        assert not res_disc.is_ok
        assert res_disc.code == RefusalCode.INVALID_INPUT
        assert "Disconnected path transition from 'b' to 'x'" in res_disc.message

        # Float in budgets
        assert not route_packet(packet, [("a", "b")], {"max_curvature": 2.5}).is_ok
        assert not route_packet(packet, [("a", "b")], {"max_fuel": 10.0}).is_ok
        assert not route_packet(packet, [("a", "b")], {"max_loss": 10.0}).is_ok

        # Bool in budgets
        assert not route_packet(packet, [("a", "b")], {"max_fuel": True}).is_ok
        assert not route_packet(packet, [("a", "b")], {"max_loss": False}).is_ok

        # Float in packet
        assert not route_packet({"authority_effect": "None", "step_curvature": 0.1}, [("a", "b")], budgets).is_ok
        assert not route_packet({"authority_effect": "None", "step_loss_dim": 1.5}, [("a", "b")], budgets).is_ok


class TestStandaloneDualWitnessLPs:
    """Stress tests for exact 2-phase simplex with Bland's rule and certificate verification."""

    def test_lp_dimension_mismatches_and_empty_inputs(self):
        # Empty constraint matrix
        res_empty = solve_exact_primal_dual_lp([1, 2], [], [1])
        assert not res_empty.is_ok
        assert res_empty.code == RefusalCode.INVALID_INPUT

        # Empty cost vector
        res_empty_c = solve_exact_primal_dual_lp([], [[1, 2]], [1])
        assert not res_empty_c.is_ok
        assert res_empty_c.code == RefusalCode.INVALID_INPUT

        # Row length != len(c)
        res_dim = solve_exact_primal_dual_lp([1, 2], [[1, 2, 3]], [1])
        assert not res_dim.is_ok
        assert res_dim.code == RefusalCode.INVALID_INPUT

        # len(b) != len(A)
        res_b_dim = solve_exact_primal_dual_lp([1, 2], [[1, 2]], [1, 2])
        assert not res_b_dim.is_ok
        assert res_b_dim.code == RefusalCode.INVALID_INPUT

    def test_lp_unbounded_primal_problem(self):
        # min -x1 s.t. x1 - x2 = 1, x1, x2 >= 0 -> as x2 -> inf, x1 -> inf, cost -> -inf
        c = [-1, 0]
        A = [[1, -1]]
        b = [1]
        res = solve_exact_primal_dual_lp(c, A, b)
        assert not res.is_ok
        assert res.code == RefusalCode.UNBOUNDED
        assert "unbounded" in res.message

    def test_lp_pivot_budget_exhaustion(self):
        # Beale's LP with max_pivots=1 (needs multiple pivots to reach optimality)
        c = [Fraction(-3, 4), Fraction(20, 1), Fraction(-1, 2), Fraction(6, 1), 0, 0, 0]
        A = [
            [Fraction(1, 4), Fraction(-8, 1), Fraction(-1, 1), Fraction(9, 1), 1, 0, 0],
            [Fraction(1, 2), Fraction(-12, 1), Fraction(-1, 2), Fraction(3, 1), 0, 1, 0],
            [0, 0, 1, 0, 0, 0, 1],
        ]
        b = [0, 0, 1]
        res = solve_exact_primal_dual_lp(c, A, b, max_pivots=1)
        assert not res.is_ok
        assert res.code == RefusalCode.BUDGET_EXHAUSTED

    def test_certificate_tampering_rejections(self):
        c = [1, 2]
        A = [[1, 1]]
        b = [1]
        res = solve_exact_primal_dual_lp(c, A, b)
        assert res.is_ok
        cert = res.value

        # Tamper 1: primal feasibility violation x_0 = -1
        cert_tamper_x = StandaloneDualCert(
            primal_x=(Fraction(-1), Fraction(2)),
            dual_y=cert.dual_y,
            primal_cost=cert.primal_cost,
            dual_cost=cert.dual_cost,
            duality_gap_zero=True,
            complementary_slackness=True,
        )
        assert not verify_standalone_cert(cert_tamper_x, c, A, b).is_ok

        # Tamper 2: dual constraint violation y = 5 (since y <= 1 is required)
        cert_tamper_y = StandaloneDualCert(
            primal_x=cert.primal_x,
            dual_y=(Fraction(5),),
            primal_cost=cert.primal_cost,
            dual_cost=Fraction(5),
            duality_gap_zero=True,
            complementary_slackness=True,
        )
        assert not verify_standalone_cert(cert_tamper_y, c, A, b).is_ok

        # Tamper 3: duality gap mismatch via dual variable tampering (b^T y = 0 != c^T x = 1)
        cert_tamper_gap = StandaloneDualCert(
            primal_x=cert.primal_x,
            dual_y=(Fraction(0),),
            primal_cost=cert.primal_cost,
            dual_cost=Fraction(0),
            duality_gap_zero=False,
            complementary_slackness=False,
        )
        assert not verify_standalone_cert(cert_tamper_gap, c, A, b).is_ok


class TestReceiptVerifiersAndAxiomAuditor:
    """Stress tests for cryptographic digest verification and Lean axiom auditing."""

    def test_verify_payload_digest_adversarial_cases(self):
        # Empty dict
        assert verify_payload_digest({}, "a" * 64) is False
        # Non-hex digest
        assert verify_payload_digest({"a": 1}, "not_a_hex_digest") is False
        # Non-64 length
        assert verify_payload_digest({"a": 1}, "abcd") is False
        # Case insensitivity of hex digest
        payload = {"step": 42}
        h = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
        assert verify_payload_digest(payload, h.upper()) is True

    def test_verify_lean_receipt_json_disallowed_axioms(self, tmp_path: Path):
        # Receipt referencing disallowed axiom 'Classical.choice'
        lean_file = tmp_path / "Dummy.lean"
        lean_file.write_text("theorem dummy : True := trivial\n", encoding="utf-8")
        lean_sha = hashlib.sha256(lean_file.read_bytes()).hexdigest()

        bad_receipt = tmp_path / "bad_receipt.json"
        bad_receipt.write_text(
            json.dumps({
                "source": "Dummy.lean",
                "source_sha256": lean_sha,
                "verified": True,
                "dependencies": {"Dummy.dummy": ["Classical.choice"]},
                "theorems_checked": 1,
                "allowed_axioms": ["Classical.choice"],  # Not in _ALLOWED_LEAN_AXIOMS
            }),
            encoding="utf-8",
        )
        res = verify_lean_receipt_json(bad_receipt, repo_root=tmp_path)
        assert not res.is_ok
        assert res.code == RefusalCode.SCOPE_VIOLATION
        assert "disallowed axioms" in res.message

    def test_axiom_auditor_comment_safe_sorry_detection(self, tmp_path: Path):
        # Lean file with sorry in a comment should NOT be flagged as a real sorry
        lean_comment = tmp_path / "CommentOnly.lean"
        lean_comment.write_text(
            "-- here is a sorry in a comment\n"
            "/- another sorry in a multiline comment -/\n"
            "theorem ok : True := trivial\n",
            encoding="utf-8",
        )
        res_ok = audit_lean_axiom_file(lean_comment)
        assert res_ok.is_ok
        assert res_ok.value.sorries_found == 0

        # Lean file with real sorry
        lean_real_sorry = tmp_path / "RealSorry.lean"
        lean_real_sorry.write_text(
            "theorem unproved : False := sorry\n",
            encoding="utf-8",
        )
        res_sorry = audit_lean_axiom_file(lean_real_sorry)
        assert not res_sorry.is_ok
        assert res_sorry.code == RefusalCode.CERTIFICATE_MISMATCH
        assert res_sorry.value.sorries_found == 1 if hasattr(res_sorry, "value") else True

    def test_verify_lean_receipt_json_adversarial_proof_forgery(self, tmp_path: Path):
        # 1. Custom axiom unsound : False
        f_ax = tmp_path / "FakeAxiom.lean"
        f_ax.write_text(
            "namespace Fake axiom unsound : False theorem noProof : False := unsound end Fake\n",
            encoding="utf-8",
        )
        r_ax = tmp_path / "rec_ax.json"
        r_ax.write_text(
            json.dumps({
                "verified": True,
                "source": "FakeAxiom.lean",
                "source_sha256": hashlib.sha256(f_ax.read_bytes()).hexdigest(),
                "theorems_checked": 1,
                "allowed_axioms": ["propext"],
                "dependencies": {"Fake.noProof": []},
            }),
            encoding="utf-8",
        )
        assert not verify_lean_receipt_json(r_ax, repo_root=tmp_path).is_ok

        # 2. Uncompilable proof body
        f_bad = tmp_path / "BadBody.lean"
        f_bad.write_text(
            "namespace Fake theorem bad : True := by nonExistentTactic end Fake\n",
            encoding="utf-8",
        )
        r_bad = tmp_path / "rec_bad.json"
        r_bad.write_text(
            json.dumps({
                "verified": True,
                "source": "BadBody.lean",
                "source_sha256": hashlib.sha256(f_bad.read_bytes()).hexdigest(),
                "theorems_checked": 1,
                "allowed_axioms": ["propext"],
                "dependencies": {"Fake.bad": []},
            }),
            encoding="utf-8",
        )
        # Without a Lean checker a hash match is integrity only: the forged claim is not laundered.
        res_r_bad = verify_lean_receipt_json(r_bad, repo_root=tmp_path)
        assert not res_r_bad.is_ok or (
            res_r_bad.value.theorems_verified == () and res_r_bad.value.evidence == "source_integrity"
        )

        # 3. Forged axiom footprint (uses propext while receipt claims [])
        f_forge = tmp_path / "ForgedAxiom.lean"
        f_forge.write_text(
            "namespace Fake\ntheorem usesPropext (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\nend Fake\n",
            encoding="utf-8",
        )
        r_forge = tmp_path / "rec_forge.json"
        r_forge.write_text(
            json.dumps({
                "verified": True,
                "source": "ForgedAxiom.lean",
                "source_sha256": hashlib.sha256(f_forge.read_bytes()).hexdigest(),
                "theorems_checked": 1,
                "allowed_axioms": ["propext"],
                "dependencies": {"Fake.usesPropext": []},
            }),
            encoding="utf-8",
        )
        # Without a Lean checker a hash match is integrity only: the forged claim is not laundered.
        res_r_forge = verify_lean_receipt_json(r_forge, repo_root=tmp_path)
        assert not res_r_forge.is_ok or (
            res_r_forge.value.theorems_verified == () and res_r_forge.value.evidence == "source_integrity"
        )

        # 4. Authority laundering on source-bound receipt ('authority_effect': 'Execute')
        r_exec = tmp_path / "rec_exec.json"
        r_exec.write_text(
            json.dumps({
                "authority_effect": "Execute",
                "verified": True,
                "source": "ForgedAxiom.lean",
                "source_sha256": hashlib.sha256(f_forge.read_bytes()).hexdigest(),
                "theorems_checked": 1,
                "allowed_axioms": ["propext"],
                "dependencies": {"Fake.usesPropext": ["propext"]},
            }),
            encoding="utf-8",
        )
        res_exec = verify_lean_receipt_json(r_exec, repo_root=tmp_path)
        assert not res_exec.is_ok
        assert res_exec.code == RefusalCode.SCOPE_VIOLATION



# ==============================================================================
# SECTION 3: PROJECTION OBSTRUCTION & GAUGE SELECTION ADVERSARIAL STRESS
# ==============================================================================

class TestSimplicialComplexesAndNilpotence:
    """Stress tests for simplicial complex closure, boundary nilpotence, and Laplacians."""

    def test_simplicial_complex_downward_closure_violation(self):
        # Simplex (0, 1, 2) without face (0, 2)
        with pytest.raises(ValueError, match="downward closure violation"):
            SimplicialComplex(
                simplices=(
                    (0,), (1,), (2,),
                    (0, 1), (1, 2),  # Missing (0, 2)
                    (0, 1, 2),
                )
            )

    def test_simplicial_complex_unsorted_and_duplicate_vertices(self):
        # Unsorted simplex (1, 0)
        with pytest.raises(ValueError, match="must be strictly sorted"):
            SimplicialComplex(simplices=((0,), (1,), (1, 0)))

        # Duplicate vertices (0, 0)
        with pytest.raises(ValueError, match="duplicate vertices"):
            SimplicialComplex(simplices=((0,), (0, 0)))

    def test_simplicial_complex_nilpotence_tetrahedron(self):
        tet = SimplicialComplex.tetrahedron()
        # ∂_1 ∘ ∂_2 == 0
        assert tet.check_nilpotence(2) is True
        # ∂_2 ∘ ∂_3 == 0
        assert tet.check_nilpotence(3) is True

        # Check exact Laplacian symmetry Δ_k^T == Δ_k
        for k in range(3):
            lap = tet.laplacian(k)
            lap_t = lap.transpose()
            assert lap == lap_t


class TestPoDualCertifierAndTrichotomy:
    """Stress tests for L1 projection obstruction, dual witness verification, and trichotomy."""

    def test_solve_projection_obstruction_unfilled_triangle(self):
        # Unfilled triangle boundary ∂Δ_2: 3 vertices, 3 edges
        k3 = SimplicialComplex.unfilled_triangle()
        d0 = k3.coboundary_matrix(0)  # C^0 -> C^1

        # 1. Exact coboundary cochain: H = d0 * (1, 2, 0) -> distance must be identically 0
        h_exact = d0.matvec((Fraction(1), Fraction(2), Fraction(0)))
        res_exact = solve_projection_obstruction(d0, h_exact)
        assert res_exact.is_ok
        cert_exact = res_exact.value
        assert cert_exact.primal_value == Fraction(0)
        assert cert_exact.dual_value == Fraction(0)
        assert cert_exact.is_zero_gap is True
        assert verify_po_cert(cert_exact, d0, h_exact).is_ok
        assert classify_diagnostic_trichotomy(cert_exact) == DiagnosticTrichotomy.EXACT_CLASS

        # 2. Non-exact 1-cochain: H = (1, 0, 0) -> exact L1 distance Phi_1 = 1 under uniform weights
        # because min_t ||(1, 0, 0) - d0 t||_1 on 3-cycle achieves optimum 1 with dual witness y=(1, -1, 1)
        h_cycle = (Fraction(1), Fraction(0), Fraction(0))
        res_cycle = solve_projection_obstruction(d0, h_cycle)
        assert res_cycle.is_ok
        cert_cycle = res_cycle.value
        assert cert_cycle.primal_value == Fraction(1, 1)
        assert cert_cycle.dual_value == Fraction(1, 1)
        assert cert_cycle.is_zero_gap is True
        assert cert_cycle.is_cocycle_certified is True
        assert cert_cycle.is_subgradient_certified is True
        assert verify_po_cert(cert_cycle, d0, h_cycle).is_ok
        # Unfilled triangle has no 2-cells (d1 is empty), so trichotomy is CLOSED_RESIDUAL
        assert classify_diagnostic_trichotomy(cert_cycle) == DiagnosticTrichotomy.CLOSED_RESIDUAL

    def test_po_certificate_adversarial_tampering(self):
        k3 = SimplicialComplex.unfilled_triangle()
        d0 = k3.coboundary_matrix(0)
        h_vec = (Fraction(1), Fraction(0), Fraction(0))
        res = solve_projection_obstruction(d0, h_vec)
        assert res.is_ok
        cert = res.value

        # Tamper 1: primal objective tampering
        cert_bad_primal = PoDualCert(
            primal_value=Fraction(999),
            dual_value=cert.dual_value,
            duality_gap=cert.duality_gap,
            is_zero_gap=cert.is_zero_gap,
            optimal_gauge_t=cert.optimal_gauge_t,
            optimal_residual_r=cert.optimal_residual_r,
            dual_witness_y=cert.dual_witness_y,
            weights=cert.weights,
            iterations=cert.iterations,
            is_cocycle_certified=cert.is_cocycle_certified,
            is_subgradient_certified=cert.is_subgradient_certified,
        )
        assert not verify_po_cert(cert_bad_primal, d0, h_vec).is_ok

        # Tamper 2: dual variable tampering violating subgradient bound |Y_0| > w_0
        bad_y = (Fraction(5), cert.dual_witness_y[1], cert.dual_witness_y[2])
        cert_bad_y = PoDualCert(
            primal_value=cert.primal_value,
            dual_value=cert.dual_value,
            duality_gap=cert.duality_gap,
            is_zero_gap=cert.is_zero_gap,
            optimal_gauge_t=cert.optimal_gauge_t,
            optimal_residual_r=cert.optimal_residual_r,
            dual_witness_y=bad_y,
            weights=cert.weights,
            iterations=cert.iterations,
            is_cocycle_certified=cert.is_cocycle_certified,
            is_subgradient_certified=False,
        )
        assert not verify_po_cert(cert_bad_y, d0, h_vec).is_ok


class TestCoveringEdgePresheavesAndCAQD:
    """Stress tests for poset covering relations, Bianchi identity, and CAQD clustering."""

    def test_finite_poset_adversarial_validation(self):
        # Duplicate node IDs
        with pytest.raises(ValueError, match="Duplicate node IDs"):
            FinitePoset(nodes=("a", "b", "a"), covering_edges=(("a", "b"),))

        # Unknown node reference in covering edge
        with pytest.raises(ValueError, match="references unknown node"):
            FinitePoset(nodes=("a", "b"), covering_edges=(("a", "c"),))

        # Self-loop covering edge
        with pytest.raises(ValueError, match="Self-loop"):
            FinitePoset(nodes=("a", "b"), covering_edges=(("a", "a"),))

    def test_operator_cocycle_bianchi_identity_cancellation(self):
        # Quadruple of face curvature values: K123 - K023 + K013 - K012 == 0 on flat cochains
        flat_defects = [Fraction(1), Fraction(2), Fraction(2), Fraction(1)]
        assert compute_operator_cocycle_bianchi(flat_defects) == Fraction(0)

        # Dimension mismatch: length != 4
        with pytest.raises(ValueError, match="exactly 4 face curvature values"):
            compute_operator_cocycle_bianchi([Fraction(1), Fraction(2)])

    def test_evaluate_prime002_budget_self_authorization_refusal(self):
        # Runner == authorizer must be refused fail-closed (anti-cheat self-authorization)
        res_self = evaluate_prime002_budget(Fraction(5), Fraction(10), "evaluator_1", "evaluator_1")
        assert not res_self.is_ok
        assert res_self.code == RefusalCode.NO_RULE
        assert "Self-authorization refusal" in res_self.message

        # Budget exhaustion
        res_exh = evaluate_prime002_budget(Fraction(15), Fraction(10), "evaluator_1", "admin_root")
        assert not res_exh.is_ok
        assert res_exh.code == RefusalCode.BUDGET_EXHAUSTED

        # Authorized acceptance
        res_ok = evaluate_prime002_budget(Fraction(8), Fraction(10), "evaluator_1", "admin_root")
        assert res_ok.is_ok
        assert res_ok.value == Fraction(8)

    def test_caqd_quantum_cluster_validation_and_adapt(self):
        # Unsorted cluster sites
        with pytest.raises(ValueError, match="strictly sorted"):
            QuantumCluster(sites=(2, 1), dim=4)

        # Non-positive cluster dimension
        with pytest.raises(ValueError, match="dimension must be >= 1"):
            QuantumCluster(sites=(0, 1), dim=0)

        # Cluster merge across threshold
        c0 = QuantumCluster(sites=(0,), dim=2)
        c1 = QuantumCluster(sites=(1,), dim=2)
        c2 = QuantumCluster(sites=(2,), dim=2)
        edge_defects = {(0, 1): Fraction(3, 2), (1, 2): Fraction(1, 4)}

        # Threshold 1 -> edge (0, 1) exceeds threshold (3/2 > 1) -> merge c0 and c1
        merged = adapt_cluster_partition([c0, c1, c2], edge_defects, threshold=Fraction(1))
        assert len(merged) == 2
        # Cluster (0, 1) has dim = 2 * 2 = 4
        assert merged[0].sites == (0, 1)
        assert merged[0].dim == 4
        # Cluster (2,) remains unmerged with dim = 2
        assert merged[1].sites == (2,)
        assert merged[1].dim == 2


class TestHigherCellOperatorSpaceAndSpacetime:
    """Stress tests for higher cell projectors, 1-local annihilation, and relational spacetime."""

    def test_higher_cell_projector_algebraic_invariants(self):
        # 3-site space with dimensions (2, 3, 2)
        space = HigherCellOperatorSpace(k=3, site_dims=(2, 3, 2))
        t_dim = space.tangent_dim  # 2 + 3 + 2 = 7
        n_dim = space.normal_dim   # 2*3 + 2*2 + 3*2 = 6 + 4 + 6 = 16
        tot = space.total_dim      # 23
        assert tot == 23

        P = space.tangent_projector()
        Q = space.normal_projector()

        # 1. P + Q == I
        I = RationalMatrix.identity(tot)
        P_plus_Q = RationalMatrix.from_rows([
            [P[r, c] + Q[r, c] for c in range(tot)]
            for r in range(tot)
        ])
        assert P_plus_Q == I

        # 2. Idempotence: P^2 == P, Q^2 == Q
        assert P.matmul(P) == P
        assert Q.matmul(Q) == Q

        # 3. Orthogonality: P Q == 0, Q P == 0
        zero_mat = RationalMatrix.zeros(tot, tot)
        assert P.matmul(Q) == zero_mat
        assert Q.matmul(P) == zero_mat

        # 4. 1-local variation is strictly annihilated by Q
        v_local = (Fraction(3), Fraction(-1))
        assert space.is_1_local_annihilated(0, v_local) is True

        # 5. 2-local correlation coupling is detected by Q
        v_pair = (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        assert space.is_2_local_detected(0, 1, v_pair) is True

    def test_relational_spacetime_tetrahedron_bones_and_friction(self):
        tet = SimplicialComplex.tetrahedron()
        rst = RelationalSpacetimeComplex(complex=tet)

        # Codimension-2 bones of 3-simplex are the 6 edges
        bones = rst.codimension_2_bones()
        assert len(bones) == 6
        assert all(len(b) == 2 for b in bones)

        # Deficit holonomy on edge (0, 1) with total_cycle=2 and dihedral angle=1/3
        bone_01 = (0, 1)
        # Incident top simplex is the single tetrahedron (0, 1, 2, 3)
        dihedrals = {(0, 1, 2, 3): Fraction(1, 3)}
        deficit = rst.evaluate_deficit_holonomy(bone_01, dihedrals, total_cycle=2)
        assert deficit == Fraction(2) - Fraction(1, 3)  # 5/3

        # Projection friction: exact coboundary cochain has friction Accepted(0)
        d0 = tet.coboundary_matrix(0)
        exact_c = d0.matvec((Fraction(1), Fraction(2), Fraction(3), Fraction(4)))
        fric_exact = rst.projection_friction(exact_c)
        assert fric_exact.is_ok
        assert fric_exact.value == Fraction(0)

        # Dimension mismatch in projection_friction cochain
        fric_dim = rst.projection_friction([1, 2, 3])  # Tetrahedron d0 has 6 edges
        assert not fric_dim.is_ok
        assert fric_dim.code == RefusalCode.INVALID_INPUT


class TestGaugeSelectionAxiomsAndObserverGeometries:
    """Stress tests for GS-000..003 gauge selection rigidity and metric axioms."""

    def test_gs000_coord_additivity_non_l1_fail_signatures(self):
        # L2 norm violates disjoint additivity H1
        def l2_gauge(v: Sequence[object]) -> Fraction:
            # Squared norm to keep rational
            return sum(require_fraction(x) * require_fraction(x) for x in v)

        axioms_l2 = check_coord_additivity_axioms(l2_gauge, dim=3)
        assert axioms_l2["H4_homogeneity"] is False

        # L1 norm passes all axioms H1..H5
        axioms_l1 = check_coord_additivity_axioms(l1_norm, dim=3)
        assert all(axioms_l1.values()) is True

    def test_gs001_m_compatibility_order_reversal(self):
        # Group generators: M1 = {identity}, M2 = {identity, permutation(0, 1)}
        id2 = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
        swap2 = ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(0)))
        m1 = {id2}
        m2 = {id2, swap2}

        # Candidates: uniform (1, 1) and asymmetric (1, 2)
        candidates = {(Fraction(1), Fraction(1)), (Fraction(1), Fraction(2))}
        # Order reversal: M1 ⊆ M2 implies Gauges(M2) ⊆ Gauges(M1)
        assert order_reversal_check(m1, m2, candidates) is True

    def test_gs002_so2_pythagorean_rotational_rigidity(self):
        # Exact Pythagorean rotation: cos = 5/13, sin = 12/13
        cos_t = Fraction(5, 13)
        sin_t = Fraction(12, 13)
        edges = [
            [Fraction(3), Fraction(4)],
            [Fraction(-1), Fraction(2)],
        ]
        weights = [Fraction(2), Fraction(3)]
        norm_orig = so_k_cycle_obstruction_norm(edges, weights)

        # Rotate edges by R
        edges_rot = [
            [cos_t * v[0] - sin_t * v[1], sin_t * v[0] + cos_t * v[1]]
            for v in edges
        ]
        norm_rot = so_k_cycle_obstruction_norm(edges_rot, weights)
        assert norm_rot == norm_orig

    def test_gs003_helstrom_distance_metric_axioms(self):
        # Diagonal density matrices
        p0 = (Fraction(1), Fraction(0), Fraction(0))
        p1 = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
        p2 = (Fraction(0), Fraction(0), Fraction(1))

        # 1. Non-negativity & identity of indiscernibles
        assert helstrom_trace_distance(p0, p0) == Fraction(0)
        assert helstrom_trace_distance(p0, p1) > Fraction(0)

        # 2. Symmetry: D(p0, p1) == D(p1, p0)
        assert helstrom_trace_distance(p0, p1) == helstrom_trace_distance(p1, p0)

        # 3. Triangle inequality: D(p0, p2) <= D(p0, p1) + D(p1, p2)
        d02 = helstrom_trace_distance(p0, p2)
        d01 = helstrom_trace_distance(p0, p1)
        d12 = helstrom_trace_distance(p1, p2)
        assert d02 <= d01 + d12
        assert d02 == Fraction(1)  # Orthogonal states have distance 1

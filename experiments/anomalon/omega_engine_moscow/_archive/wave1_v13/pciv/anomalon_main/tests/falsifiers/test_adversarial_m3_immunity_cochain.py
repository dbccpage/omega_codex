"""Empirical Adversarial Challenge Suite for Milestone 3 Features 13 & 14.

Covers:
- Feature 13: Transitive Immunity Shortest-Hop Attenuation, Global Custody Revocation,
  Zero-Width Unicode Boundary Injection, Seed Fence Integrity Violation.
- Feature 14: DER-54 Cochain Trichotomy Spectrum (Exact, ClosedResidual, ActiveClosureFailure),
  Exact Rational LP Dual Witness Zero-Gap Certification, Tampered Dual Witness Rejection,
  Zero-Float Law Enforcement.

AuthorityEffect: None.
Zero-Float Law: Uses exact rational arithmetic (fractions.Fraction).
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from omega_engine_prompt_civilization.domain.causal_witness import seal_lineage_witness
from omega_engine_prompt_civilization.domain.models import ProtectedSpanV1
from omega_engine_prompt_civilization.profile.cochain_profile import (
    PROMPT_COCHAIN_COMPLEX_PROFILE,
    ComplexConditionFailed,
    ExactMatrix,
    HigherDifferentialUnavailable,
    TrichotomyStatus,
    _matmul,
    _parse_matrix,
    _parse_vector,
    solve_exact_l1_primal_dual,
    verify_phi1_dual_certificate,
)
from omega_engine_prompt_civilization.use_cases.genealogy import (
    LineageGraphV1,
    RelationshipType,
)
from omega_engine_prompt_civilization.use_cases.immunity import (
    ZERO_WIDTH_CHARS,
    FencedPromptArtifactV1,
    GlobalCustodyRegistryV1,
    ProtectedSpanEvolutionV1,
    TransitiveImmunityEngineV1,
)

# =============================================================================
# FEATURE 13: TRANSITIVE IMMUNITY & PROTECTED SPANS ADVERSARIAL STRESS TESTS
# =============================================================================

class TestFeature13TransitiveImmunityAttenuation:
    """Stress-test reverse-BFS attenuation bound, cutoff, and shortest-path resolution."""

    def test_ten_node_chain_attenuation_bound(self) -> None:
        """Chain of 10 nodes: assert hops 1..5 have weights 1/2^d, hops >= 6 excluded."""
        graph = LineageGraphV1()
        nodes = [f"node_{i}" for i in range(10)]
        for i in range(len(nodes) - 1):
            u, v = nodes[i], nodes[i + 1]
            receipt = seal_lineage_witness(u, v, "DirectMutation")
            graph.add_edge(u, v, RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

        registry = GlobalCustodyRegistryV1()
        engine = TransitiveImmunityEngineV1(max_backward_hops=10)

        receipts = engine.propagate_backward(
            graph_or_edges=graph,
            current_prompt_id="node_9",
            rule_id="RULE-M3-ATTENUATION",
            custody_registry=registry,
        )

        receipt_map = {r.ancestor_id: r for r in receipts}

        # Assert hops 1..5 are present with exact rational weights 1/2^d
        expected_weights = {
            "node_8": (1, Fraction(1, 2)),
            "node_7": (2, Fraction(1, 4)),
            "node_6": (3, Fraction(1, 8)),
            "node_5": (4, Fraction(1, 16)),
            "node_4": (5, Fraction(1, 32)),
        }
        for node_id, (expected_hop, expected_w) in expected_weights.items():
            assert node_id in receipt_map, f"{node_id} should be included within 5 hops"
            assert receipt_map[node_id].hop_distance == expected_hop
            assert receipt_map[node_id].attenuation_weight == expected_w
            assert receipt_map[node_id].armed is True
            assert receipt_map[node_id].authority_effect == "None"

        # Assert hops >= 6 are completely excluded
        excluded_nodes = ["node_3", "node_2", "node_1", "node_0"]
        for node_id in excluded_nodes:
            assert node_id not in receipt_map, f"{node_id} (hop >= 6) must be excluded"

        # Assert exactly 5 receipts returned
        assert len(receipts) == 5

    def test_custom_lower_hop_ceiling(self) -> None:
        """When max_backward_hops=3, only hops 1..3 must be admitted."""
        graph = LineageGraphV1()
        nodes = [f"n_{i}" for i in range(7)]
        for i in range(len(nodes) - 1):
            receipt = seal_lineage_witness(nodes[i], nodes[i + 1], "DirectMutation")
            graph.add_edge(nodes[i], nodes[i + 1], RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

        engine = TransitiveImmunityEngineV1(max_backward_hops=3)
        receipts = engine.propagate_backward(
            graph_or_edges=graph,
            current_prompt_id="n_6",
            rule_id="RULE-SHORT-CEILING",
        )
        assert len(receipts) == 3
        ancestor_ids = [r.ancestor_id for r in receipts]
        assert ancestor_ids == ["n_5", "n_4", "n_3"]

    def test_shortest_hop_resolution_over_dag_shortcuts(self) -> None:
        """When multiple paths exist to an ancestor, shortest-path distance is used."""
        graph = LineageGraphV1()
        # Path 1: root -> p1 -> p2 -> p3 -> p4 -> target (hop 5)
        # Path 2: root -> shortcut -> target (hop 2)
        edges = [
            ("root", "p1"), ("p1", "p2"), ("p2", "p3"), ("p3", "p4"), ("p4", "target"),
            ("root", "shortcut"), ("shortcut", "target"),
        ]
        for u, v in edges:
            receipt = seal_lineage_witness(u, v, "DirectMutation")
            graph.add_edge(u, v, RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

        engine = TransitiveImmunityEngineV1(max_backward_hops=5)
        receipts = engine.propagate_backward(
            graph_or_edges=graph,
            current_prompt_id="target",
            rule_id="RULE-SHORTCUT",
        )
        receipt_map = {r.ancestor_id: r for r in receipts}
        assert "root" in receipt_map
        # Distance must be 2 (weight 1/4), NOT 5 (weight 1/32)
        assert receipt_map["root"].hop_distance == 2
        assert receipt_map["root"].attenuation_weight == Fraction(1, 4)

    def test_invalid_parameters_raise_typed_refusals(self) -> None:
        """Negative hops, boolean hops, or horizon reset must raise typed exceptions."""
        with pytest.raises(ValueError, match="exact non-negative integer"):
            TransitiveImmunityEngineV1(max_backward_hops=-1)

        with pytest.raises(ValueError, match="exact non-negative integer"):
            TransitiveImmunityEngineV1(max_backward_hops=True)  # type: ignore

        engine = TransitiveImmunityEngineV1(max_backward_hops=5)
        with pytest.raises(ValueError, match="HORIZON_RESET_PROHIBITED"):
            engine.propagate_backward(
                graph_or_edges=[],
                current_prompt_id="leaf",
                rule_id="RULE-1",
                pretend_as_new_origin=True,
            )

        with pytest.raises(ValueError, match="current_prompt_id must be a non-empty string"):
            engine.propagate_backward(
                graph_or_edges=[],
                current_prompt_id="",
                rule_id="RULE-1",
            )

        with pytest.raises(ValueError, match="rule_id must be a non-empty string"):
            engine.propagate_backward(
                graph_or_edges=[],
                current_prompt_id="valid_node",
                rule_id="",
            )


class TestFeature13RevocationOverride:
    """Stress-test GlobalCustodyRegistryV1 revocation override across multi-rule topologies."""

    def test_revocation_disarms_all_descendant_receipts_immediately(self) -> None:
        """Calling revoke_rule_version immediately disarms all downstream/attenuated receipts."""
        graph = LineageGraphV1()
        chain = ["root", "hop1", "hop2", "hop3", "leaf"]
        for i in range(len(chain) - 1):
            receipt = seal_lineage_witness(chain[i], chain[i + 1], "DirectMutation")
            graph.add_edge(chain[i], chain[i + 1], RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

        registry = GlobalCustodyRegistryV1()
        engine = TransitiveImmunityEngineV1(max_backward_hops=5)

        receipts_rule_a = engine.propagate_backward(
            graph_or_edges=graph,
            current_prompt_id="leaf",
            rule_id="RULE_SECURITY_A",
            custody_registry=registry,
        )
        receipts_rule_b = engine.propagate_backward(
            graph_or_edges=graph,
            current_prompt_id="leaf",
            rule_id="RULE_QUALITY_B",
            custody_registry=registry,
        )

        # Before revocation: all receipts armed
        assert all(r.armed for r in receipts_rule_a)
        assert all(r.armed for r in receipts_rule_b)

        # Revoke RULE_SECURITY_A
        registry.revoke_rule_version("RULE_SECURITY_A")

        # Refresh custody on receipts
        refreshed_a = engine.refresh_custody(receipts_rule_a, registry)
        refreshed_b = engine.refresh_custody(receipts_rule_b, registry)

        # Assert all Rule A receipts disarmed, Rule B still armed
        assert all(not r.armed for r in refreshed_a)
        assert all(r.armed for r in refreshed_b)

        # Direct registry query check
        for node in chain:
            assert registry.is_armed(node, "RULE_SECURITY_A") is False
            assert registry.is_armed(node, "RULE_QUALITY_B") is (node in ["root", "hop1", "hop2", "hop3"])

    def test_propagate_backward_after_revocation_yields_disarmed_receipts(self) -> None:
        """If a rule was revoked before propagation, newly returned receipts must be disarmed."""
        graph = LineageGraphV1()
        receipt = seal_lineage_witness("p1", "c1", "DirectMutation")
        graph.add_edge("p1", "c1", RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

        registry = GlobalCustodyRegistryV1()
        registry.revoke_rule_version("PRE_REVOKED_RULE")

        engine = TransitiveImmunityEngineV1()
        receipts = engine.propagate_backward(
            graph_or_edges=graph,
            current_prompt_id="c1",
            rule_id="PRE_REVOKED_RULE",
            custody_registry=registry,
        )
        assert len(receipts) == 1
        assert receipts[0].armed is False

    def test_multi_rule_custody_isolation_and_idempotence(self) -> None:
        """Revocation of one rule never disarms another, and refresh_custody is strictly idempotent."""
        graph = LineageGraphV1()
        for u, v in [("a", "b"), ("b", "c")]:
            r = seal_lineage_witness(u, v, "DirectMutation")
            graph.add_edge(u, v, RelationshipType.DIRECT_MUTATION, witness_receipt=r)

        reg = GlobalCustodyRegistryV1()
        engine = TransitiveImmunityEngineV1(max_backward_hops=5)

        r_alpha = engine.propagate_backward(graph_or_edges=graph, current_prompt_id="c", rule_id="ALPHA", custody_registry=reg)
        r_beta = engine.propagate_backward(graph_or_edges=graph, current_prompt_id="c", rule_id="BETA", custody_registry=reg)
        r_gamma = engine.propagate_backward(graph_or_edges=graph, current_prompt_id="c", rule_id="GAMMA", custody_registry=reg)

        reg.revoke_rule_version("ALPHA")
        reg.revoke_rule_version("GAMMA")

        ref_alpha = engine.refresh_custody(r_alpha, reg)
        ref_beta = engine.refresh_custody(r_beta, reg)
        ref_gamma = engine.refresh_custody(r_gamma, reg)

        assert all(not r.armed for r in ref_alpha)
        assert all(r.armed for r in ref_beta)
        assert all(not r.armed for r in ref_gamma)

        # Idempotence: refreshing already disarmed/armed receipts yields identical state
        ref_alpha_2 = engine.refresh_custody(ref_alpha, reg)
        assert ref_alpha == ref_alpha_2


class TestFeature13ZeroWidthUnicodeAndSeedFencing:
    """Stress-test zero-width unicode injection and seed span corruption defenses."""

    @pytest.mark.parametrize("zwc", ZERO_WIDTH_CHARS)
    def test_zero_width_unicode_injected_inside_seed_refused(self, zwc: str) -> None:
        """Attempt to inject zero-width unicode character strictly inside seed span."""
        evolution = ProtectedSpanEvolutionV1()
        prefix = b"SYSTEM_PREFIX:\n"
        seed = b"FROZEN_SEED_CORE_CONTENT\n"
        suffix = b"USER_SUFFIX:\n"

        artifact = evolution.create_fenced_template(
            prefix_bytes=prefix,
            seed_bytes=seed,
            suffix_bytes=suffix,
        )

        seed_start = len(prefix)

        # Edit strictly inside seed
        with pytest.raises((PermissionError, ValueError)):
            evolution.mutate_governed_span(
                artifact,
                edit_start_byte=seed_start + 4,
                edit_end_byte=seed_start + 8,
                replacement_bytes=f"INJ{zwc}".encode("utf-8"),
            )

    @pytest.mark.parametrize("zwc", ZERO_WIDTH_CHARS)
    def test_zero_width_unicode_adjacent_to_seed_boundaries_refused(self, zwc: str) -> None:
        """Attempt to inject zero-width unicode immediately adjacent to seed start or end."""
        evolution = ProtectedSpanEvolutionV1()
        prefix = b"1234567890"  # 10 bytes: 0..10
        seed = b"SEED_CORE_1234"  # 14 bytes: 10..24
        suffix = b"abcdefghij"  # 10 bytes: 24..34

        artifact = evolution.create_fenced_template(
            prefix_bytes=prefix,
            seed_bytes=seed,
            suffix_bytes=suffix,
        )

        seed_start = 10
        seed_end = 24

        # 1. Edit touching start boundary from left: edit_end_byte == seed_start (10)
        with pytest.raises(PermissionError, match="PROTECTED_SPAN_MUTATION_REFUSED"):
            evolution.mutate_governed_span(
                artifact,
                edit_start_byte=6,
                edit_end_byte=seed_start,
                replacement_bytes=f"test{zwc}".encode("utf-8"),
            )

        # 2. Edit touching end boundary from right: edit_start_byte == seed_end (24)
        with pytest.raises(PermissionError, match="PROTECTED_SPAN_MUTATION_REFUSED"):
            evolution.mutate_governed_span(
                artifact,
                edit_start_byte=seed_end,
                edit_end_byte=28,
                replacement_bytes=f"{zwc}test".encode("utf-8"),
            )

    @pytest.mark.parametrize("zwc", ZERO_WIDTH_CHARS)
    def test_zero_width_unicode_in_initial_seed_template_refused(self, zwc: str) -> None:
        """Zero-width character embedded in seed bytes during template creation is refused."""
        evolution = ProtectedSpanEvolutionV1()
        with pytest.raises(ValueError, match="SEED_FENCE_INTEGRITY_VIOLATION"):
            evolution.create_fenced_template(
                prefix_bytes=b"prefix:",
                seed_bytes=f"seed_with_{zwc}_tamper".encode("utf-8"),
                suffix_bytes=b"suffix:",
            )

    def test_seed_fence_integrity_tampering_scenarios(self) -> None:
        """Direct tampering of seed bytes, composite bytes, or sha256 raises SEED_FENCE_INTEGRITY_VIOLATION."""
        evolution = ProtectedSpanEvolutionV1()
        artifact = evolution.create_fenced_template(
            prefix_bytes=b"PREFIX_",
            seed_bytes=b"IMMUTABLE_SEED_DATA",
            suffix_bytes=b"_SUFFIX",
        )
        assert evolution.verify_seed_integrity(artifact) is True

        # Scenario 1: One corrupted byte in composite bytes inside seed span
        corrupted_bytes = bytearray(artifact.composite_bytes)
        corrupted_bytes[artifact.seed_span.start_byte + 2] ^= 0xFF
        tampered_artifact = FencedPromptArtifactV1(
            composite_bytes=bytes(corrupted_bytes),
            seed_span=artifact.seed_span,
            seed_bytes=artifact.seed_bytes,
            seed_sha256=artifact.seed_sha256,
        )
        with pytest.raises(ValueError, match="SEED_FENCE_INTEGRITY_VIOLATION"):
            evolution.verify_seed_integrity(tampered_artifact)

        # Scenario 2: Truncated composite bytes (seed span overflows length)
        truncated_bytes = artifact.composite_bytes[: artifact.seed_span.start_byte + 2]
        overflow_artifact = FencedPromptArtifactV1(
            composite_bytes=truncated_bytes,
            seed_span=artifact.seed_span,
            seed_bytes=artifact.seed_bytes,
            seed_sha256=artifact.seed_sha256,
        )
        with pytest.raises(ValueError, match="SEED_FENCE_INTEGRITY_VIOLATION"):
            evolution.verify_seed_integrity(overflow_artifact)

        # Scenario 3: Forged seed_sha256 digest
        forged_sha_artifact = FencedPromptArtifactV1(
            composite_bytes=artifact.composite_bytes,
            seed_span=artifact.seed_span,
            seed_bytes=artifact.seed_bytes,
            seed_sha256="0" * 64,
        )
        with pytest.raises(ValueError, match="SEED_FENCE_INTEGRITY_VIOLATION"):
            evolution.verify_seed_integrity(forged_sha_artifact)

        # Scenario 4: Empty seed bytes rejected at construction
        with pytest.raises(ValueError, match="EMPTY_SEED_BYTES"):
            evolution.create_fenced_template(
                prefix_bytes=b"pre",
                seed_bytes=b"",
                suffix_bytes=b"post",
            )

    def test_multi_protected_spans_expansion_and_contraction_offsets(self) -> None:
        """Mutations before seed or between spans correctly preserve seed and extra protected fences."""
        evolution = ProtectedSpanEvolutionV1()
        # Layout:
        # prefix (10 bytes: 0..10): b"1234567890"
        # seed (10 bytes: 10..20):   b"SEED_VALUE"
        # middle (10 bytes: 20..30): b"MID_REGION"
        # extra (10 bytes: 30..40):  b"EXTRA_SPAN"
        # suffix (10 bytes: 40..50): b"END_SUFFIX"
        prefix = b"1234567890"
        seed = b"SEED_VALUE"
        middle = b"MID_REGION"
        extra = b"EXTRA_SPAN"
        suffix = b"END_SUFFIX"

        extra_span = ProtectedSpanV1(name="extra_fence", start_byte=30, end_byte=40)
        artifact = evolution.create_fenced_template(
            prefix_bytes=prefix,
            seed_bytes=seed,
            suffix_bytes=middle + extra + suffix,
            extra_protected_spans=[extra_span],
        )

        assert artifact.seed_span.start_byte == 10
        assert artifact.seed_span.end_byte == 20
        assert artifact.extra_protected_spans[0].start_byte == 30
        assert artifact.extra_protected_spans[0].end_byte == 40
        assert evolution.verify_seed_integrity(artifact) is True

        # Test A: Expansion before seed: edit prefix [0, 4] replaced with 8 bytes (+4 delta)
        expanded_artifact = evolution.mutate_governed_span(
            artifact,
            edit_start_byte=0,
            edit_end_byte=4,
            replacement_bytes=b"EXPANDED",
        )
        assert expanded_artifact.seed_span.start_byte == 14
        assert expanded_artifact.seed_span.end_byte == 24
        assert expanded_artifact.extra_protected_spans[0].start_byte == 34
        assert expanded_artifact.extra_protected_spans[0].end_byte == 44
        assert evolution.verify_seed_integrity(expanded_artifact) is True

        # Test B: Contraction before seed: edit prefix [0, 8] replaced with 2 bytes (-6 delta)
        contracted_artifact = evolution.mutate_governed_span(
            expanded_artifact,
            edit_start_byte=0,
            edit_end_byte=8,
            replacement_bytes=b"AB",
        )
        assert contracted_artifact.seed_span.start_byte == 8
        assert contracted_artifact.seed_span.end_byte == 18
        assert contracted_artifact.extra_protected_spans[0].start_byte == 28
        assert contracted_artifact.extra_protected_spans[0].end_byte == 38
        assert evolution.verify_seed_integrity(contracted_artifact) is True

        # Test C: Mutation between seed and extra span (in middle region)
        # Seed ends at 18; extra starts at 28. Edit [20, 24] with b"MUTATED" (+3 delta)
        mid_mutated = evolution.mutate_governed_span(
            contracted_artifact,
            edit_start_byte=20,
            edit_end_byte=24,
            replacement_bytes=b"MUTATED",
        )
        # Seed span must NOT shift (edit is after seed)
        assert mid_mutated.seed_span.start_byte == 8
        assert mid_mutated.seed_span.end_byte == 18
        # Extra span MUST shift by +3
        assert mid_mutated.extra_protected_spans[0].start_byte == 31
        assert mid_mutated.extra_protected_spans[0].end_byte == 41
        assert evolution.verify_seed_integrity(mid_mutated) is True


# =============================================================================
# FEATURE 14: DER-54 COCHAIN TRICHOTOMY & LP DUAL WITNESS ADVERSARIAL STRESS TESTS
# =============================================================================

class TestFeature14TrichotomyCoverage:
    """Stress-test empirical classification across all 3 DER-54 states."""

    def test_state_exact_zero_phi1_and_zero_gamma2(self) -> None:
        """State 1 (Exact): omega in im(d0) => Phi1 = 0, Gamma2 = 0, halts_retries = False."""
        # Bigon complex: C0 = Q^1, C1 = Q^2, C2 = Q^1
        d0 = [[1], [1]]
        d1 = [[1, -1]]
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0, d1)

        # omega = d0 * [7] = [7, 7]^T
        omega = (Fraction(7, 1), Fraction(7, 1))
        res = admitted.evaluate_1cochain(omega)

        assert res.status == TrichotomyStatus.EXACT
        assert res.phi1 == Fraction(0, 1)
        assert res.gamma2 == Fraction(0, 1)
        assert res.duality_gap == Fraction(0, 1)
        assert res.certificate_verified is True
        assert res.halts_retries is False

    def test_state_closed_residual_non_trivial_h1(self) -> None:
        """State 2 (ClosedResidual): d1 omega = 0 but omega not in im(d0) => Phi1 > 0, Gamma2 = 0, halts_retries = False."""
        # Triangle cycle without 2-cell: non-bounding 1-cycle
        d0 = [
            [-1, 1, 0],
            [0, -1, 1],
            [1, 0, -1],
        ]
        d1 = [[0, 0, 0]]
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0, d1)

        # omega = (3, 3, 3) is a cycle (d1 * omega = 0) but orthogonal to im(d0)
        omega = (Fraction(3, 1), Fraction(3, 1), Fraction(3, 1))
        res = admitted.evaluate_1cochain(omega)

        assert res.status == TrichotomyStatus.CLOSED_RESIDUAL
        assert res.phi1 > Fraction(0, 1)
        assert res.gamma2 == Fraction(0, 1)
        assert res.duality_gap == Fraction(0, 1)
        assert res.certificate_verified is True
        assert res.halts_retries is False

    def test_state_active_closure_failure_halts_retries(self) -> None:
        """State 3 (ActiveClosureFailure): d1 omega != 0 => Gamma2 > 0 and halts_retries = True."""
        d0 = [[1], [1]]
        d1 = [[1, -1]]
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0, d1)

        # Candidate with active boundary violation: omega = (5, 2)
        # d1 * omega = 5 - 2 = 3 => Gamma2 = 3 > 0
        omega = (Fraction(5, 1), Fraction(2, 1))
        res = admitted.evaluate_1cochain(omega)

        assert res.status == TrichotomyStatus.ACTIVE_CLOSURE_FAILURE
        assert res.gamma2 == Fraction(3, 1)
        assert res.halts_retries is True

    def test_2d_simplicial_triangulation_mesh_trichotomy(self) -> None:
        """Test DER-54 spectrum on a 2D triangulated mesh (4 vertices, 5 edges, 2 faces)."""
        # Complex:
        # C0 = Q^4 (vertices 0, 1, 2, 3)
        # C1 = Q^5 (edges e01, e12, e23, e30, e02)
        # C2 = Q^2 (faces f012, f023)
        d0_data = [
            [-1, 1, 0, 0],   # e01: v1 - v0
            [0, -1, 1, 0],   # e12: v2 - v1
            [0, 0, -1, 1],   # e23: v3 - v2
            [1, 0, 0, -1],   # e30: v0 - v3
            [-1, 0, 1, 0],   # e02: v2 - v0
        ]
        d1_data = [
            [1, 1, 0, 0, -1],  # f012: e01 + e12 - e02
            [0, 0, 1, 1, 1],   # f023: e23 + e30 + e02
        ]

        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0_data, d1_data)
        assert admitted.phi1 == Fraction(0, 1)
        assert admitted.c0_dim == 4
        assert admitted.c1_dim == 5
        assert admitted.c2_dim == 2

        # 1. Exact case: omega = d0 * [1, 2, 4, 8]^T
        p_vec = [Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(8, 1)]
        d0_mat = _parse_matrix(d0_data)
        p_mat = ExactMatrix(rows=4, cols=1, data=tuple(p_vec))
        exact_omega = _matmul(d0_mat, p_mat)

        res_exact = admitted.evaluate_1cochain(exact_omega)
        assert res_exact.status == TrichotomyStatus.EXACT
        assert res_exact.phi1 == Fraction(0, 1)
        assert res_exact.gamma2 == Fraction(0, 1)
        assert res_exact.halts_retries is False
        assert res_exact.certificate_verified is True

        # 2. Active closure failure: outer boundary cycle with broken orientation
        # omega = [2, 0, 0, 0, 0] => d1 * omega = [2, 0] != 0
        res_active = admitted.evaluate_1cochain([2, 0, 0, 0, 0])
        assert res_active.status == TrichotomyStatus.ACTIVE_CLOSURE_FAILURE
        assert res_active.gamma2 == Fraction(2, 1)
        assert res_active.halts_retries is True

        # 3. Closed residual on punctured complex (remove 2-cells so d1 = [[0,0,0,0,0]])
        punctured = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0_data, [[0, 0, 0, 0, 0]])
        # Outer boundary [1, 1, 1, 1, 0] is a 1-cycle (sum = 0 along loop) but not in im(d0)
        res_closed = punctured.evaluate_1cochain([1, 1, 1, 1, 0])
        assert res_closed.status == TrichotomyStatus.CLOSED_RESIDUAL
        assert res_closed.gamma2 == Fraction(0, 1)
        assert res_closed.phi1 > Fraction(0, 1)
        assert res_closed.halts_retries is False
        assert res_closed.certificate_verified is True


class TestFeature14LPDualWitnessZeroGapVerification:
    """Stress-test LP dual witness feasibility, zero duality gap, and perturbation rejection."""

    def test_dual_feasibility_and_strong_duality_on_cycle(self) -> None:
        """Verify d0^T y = 0, ||y||_infty <= w, and y^T omega == Phi1 with zero gap."""
        d0_mat = _parse_matrix([
            [-1, 1, 0],
            [0, -1, 1],
            [1, 0, -1],
        ])
        omega_vec = _parse_vector([Fraction(2, 1), Fraction(2, 1), Fraction(2, 1)], 3)
        weights = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]

        alpha, residual, dual_witness, phi1, verified = solve_exact_l1_primal_dual(
            d0_mat, omega_vec, weights
        )

        assert verified is True
        assert phi1 > Fraction(0, 1)

        # 1. Dual feasibility check: d0^T * y == 0
        d0_t = d0_mat.transpose()
        d0_t_y = _matmul(d0_t, dual_witness)
        assert d0_t_y.is_zero()

        # 2. Dual bound: |y_i| <= w_i
        for i in range(3):
            assert abs(dual_witness.data[i]) <= weights[i]

        # 3. Strong duality: y^T omega == sum w_i |r_i| == Phi1
        dual_obj = sum(dual_witness.data[i] * omega_vec.data[i] for i in range(3))
        primal_obj = sum(weights[i] * abs(residual.data[i]) for i in range(3))
        assert dual_obj == phi1
        assert primal_obj == phi1

    @pytest.mark.parametrize("eps", [Fraction(1, 100), Fraction(-1, 100), Fraction(1, 1)])
    def test_tampered_dual_witness_circulation_refused(self, eps: Fraction) -> None:
        """Perturbing dual witness y by epsilon must invalidate certificate verification."""
        d0_mat = _parse_matrix([
            [-1, 1, 0],
            [0, -1, 1],
            [1, 0, -1],
        ])
        omega_vec = _parse_vector([Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)], 3)
        weights = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]

        alpha, residual, dual_witness, phi1, verified = solve_exact_l1_primal_dual(
            d0_mat, omega_vec, weights
        )
        assert verified is True

        # Tamper dual witness by adding epsilon to first component
        tampered_y_data = list(dual_witness.data)
        tampered_y_data[0] += eps
        tampered_y = ExactMatrix(rows=3, cols=1, data=tuple(tampered_y_data))

        is_valid = verify_phi1_dual_certificate(
            d0=d0_mat,
            omega=omega_vec,
            weights=weights,
            alpha=alpha,
            residual=residual,
            dual_witness=tampered_y,
            reported_phi1=phi1,
        )
        assert is_valid is False

    def test_tampered_dual_bound_violation_refused(self) -> None:
        """Setting dual witness component to exceed weight bound |y_i| > w_i must fail verification."""
        d0_mat = _parse_matrix([[1], [1]])
        omega_vec = _parse_vector([Fraction(2, 1), Fraction(2, 1)], 2)
        weights = [Fraction(1, 1), Fraction(1, 1)]

        alpha, residual, dual_witness, phi1, _ = solve_exact_l1_primal_dual(d0_mat, omega_vec, weights)

        # Set y[0] = 2 > w[0] (1)
        bad_y = ExactMatrix(rows=2, cols=1, data=(Fraction(2, 1), Fraction(-2, 1)))
        is_valid = verify_phi1_dual_certificate(
            d0=d0_mat,
            omega=omega_vec,
            weights=weights,
            alpha=alpha,
            residual=residual,
            dual_witness=bad_y,
            reported_phi1=phi1,
        )
        assert is_valid is False

    def test_tampered_reported_phi1_refused(self) -> None:
        """Tampering reported_phi1 to diverge from actual duality value must fail certificate check."""
        d0_mat = _parse_matrix([[-1, 1], [1, -1]])
        omega_vec = _parse_vector([Fraction(1, 1), Fraction(2, 1)], 2)
        weights = [Fraction(1, 1), Fraction(1, 1)]

        alpha, residual, dual_witness, phi1, verified = solve_exact_l1_primal_dual(d0_mat, omega_vec, weights)

        is_valid = verify_phi1_dual_certificate(
            d0=d0_mat,
            omega=omega_vec,
            weights=weights,
            alpha=alpha,
            residual=residual,
            dual_witness=dual_witness,
            reported_phi1=phi1 + Fraction(1, 10),
        )
        assert is_valid is False

    def test_evaluate_1cochain_unverified_refusal_with_tampered_residual(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        """evaluate_1cochain must refuse when solver emits mismatched primal residual."""
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[-1, 1, 0], [0, -1, 1], [1, 0, -1]], [[0, 0, 0]])
        omega = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))

        from omega_engine_prompt_civilization.profile.cochain_profile import (
            ExactMatrix,
        )
        from omega_engine_prompt_civilization.profile.cochain_profile import (
            solve_exact_l1_primal_dual as original_solve,
        )

        def tampered_residual_solve(d0_m, om_v, weights=None):
            pot, res, dw, phi, _ = original_solve(d0_m, om_v, weights)
            # Add perturbation to residual
            tampered_r = ExactMatrix(rows=res.rows, cols=res.cols, data=(res.data[0] + Fraction(1, 2), res.data[1], res.data[2]))
            return (pot, tampered_r, dw, phi, False)

        monkeypatch.setattr(
            "omega_engine_prompt_civilization.profile.cochain_profile.solve_exact_l1_primal_dual",
            tampered_residual_solve,
        )

        with pytest.raises(ComplexConditionFailed) as exc_info:
            admitted.evaluate_1cochain(omega)

        err_msg = str(exc_info.value)
        assert "DUAL_CERTIFICATE_VERIFICATION_FAILED" in err_msg
        assert "primal_residual_mismatch=1/2" in err_msg


class TestFeature14ZeroFloatLawEnforcement:
    """Stress-test Zero-Float Law: any floating point value injected into matrices or cochains is refused."""

    @pytest.mark.parametrize("bad_val", [1.0, 0.5, 1e-4, float("nan"), float("inf"), -2.5])
    def test_float_in_d0_matrix_refused(self, bad_val: float) -> None:
        """Floating point values in d0 must raise ComplexConditionFailed."""
        with pytest.raises(ComplexConditionFailed, match="entry is not an exact integer or rational"):
            PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[bad_val], [1]], [[1, -1]])

    @pytest.mark.parametrize("bad_val", [1.0, 0.0, -0.1, 3.14159])
    def test_float_in_d1_matrix_refused(self, bad_val: float) -> None:
        """Floating point values in d1 must raise ComplexConditionFailed."""
        with pytest.raises(ComplexConditionFailed, match="entry is not an exact integer or rational"):
            PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[bad_val, -1]])

    @pytest.mark.parametrize("bad_val", [1.0, 0.5, 1e-3, -1.0])
    def test_float_in_candidate_omega_refused(self, bad_val: float) -> None:
        """Floating point values in candidate 1-cochain omega must raise ComplexConditionFailed."""
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, -1]])
        with pytest.raises(ComplexConditionFailed, match="entry is not an exact integer or rational"):
            admitted.evaluate_1cochain([bad_val, 1])

    @pytest.mark.parametrize("bad_val", [1.0, 0.5, 2.0])
    def test_float_in_weights_refused(self, bad_val: float) -> None:
        """Floating point values in cochain evaluation weights must raise ComplexConditionFailed."""
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, -1]])
        with pytest.raises(ComplexConditionFailed, match="entry is not an exact integer or rational"):
            admitted.evaluate_1cochain([Fraction(1, 1), Fraction(1, 1)], weights=[bad_val, 1])

    @pytest.mark.parametrize("bad_weight", [0, -1, Fraction(0, 1), Fraction(-3, 2)])
    def test_non_positive_weights_refused(self, bad_weight: object) -> None:
        """Zero or negative weights must raise ComplexConditionFailed."""
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, -1]])
        with pytest.raises(ComplexConditionFailed, match="All weights must be strictly positive"):
            admitted.evaluate_1cochain([Fraction(1, 1), Fraction(1, 1)], weights=[bad_weight, 1])

    def test_weight_length_and_type_mismatches_refused(self) -> None:
        """Weights length mismatch or non-sequence weights must raise ComplexConditionFailed."""
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, -1]])
        # Length mismatch: 3 weights for 2 edges
        with pytest.raises(ComplexConditionFailed, match="Weights length 3 does not match C1 dim 2"):
            admitted.evaluate_1cochain([1, 1], weights=[1, 1, 1])

        # Non-sequence weights
        with pytest.raises(ComplexConditionFailed, match="Weights must be a sequence of positive exact rationals"):
            admitted.evaluate_1cochain([1, 1], weights="invalid_weights")  # type: ignore

    def test_candidate_vector_dimension_mismatch_refused(self) -> None:
        """Candidate 1-cochain dimension mismatch must raise ComplexConditionFailed."""
        admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, -1]])
        with pytest.raises(ComplexConditionFailed, match="Vector length 3 != expected dim 2"):
            admitted.evaluate_1cochain([1, 1, 1])

    def test_complex_dimension_mismatch_and_non_zero_differential_refused(self) -> None:
        """Non-composing dimensions or d1 * d0 != 0 must raise ComplexConditionFailed."""
        # Dimension mismatch: d1.cols (3) != d0.rows (2)
        with pytest.raises(ComplexConditionFailed, match="dimensions do not compose"):
            PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, 1, 1]])

        # Non-zero composition: d1 * d0 = [[1, 0]] * [[1], [1]] = [[1]] != 0
        with pytest.raises(ComplexConditionFailed, match="complex condition failed"):
            PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, 0]])

        # Missing d1 raises HigherDifferentialUnavailable
        with pytest.raises(HigherDifferentialUnavailable):
            PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], None)

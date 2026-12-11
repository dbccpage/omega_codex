"""Empirical adversarial challenge and stress-test suite for Milestone 3 (Features 10, 11, 12).

Adversarially probes:
1. Feature 10 (SYS-PCIV-008 Persistence & Crash Recovery):
   - Tampered journal attack (in-memory & disk-backed): modifying payload of event 0, 1, or 2
     asserts EVENT_DIGEST_TAMPERED, is_consistent=False, and exact verified_event_count.
   - Broken hash chain: altering prev_sha256 in record 2 asserts HASH_CHAIN_MISMATCH.
   - Sequence gap: deleting record 1 asserts SEQUENCE_GAP.
   - Truncated crash tail: appending partial JSON lines asserts TRUNCATED_JSON_RECORD.
   - Duplicate key smuggling: lines with duplicate object keys assert DUPLICATE_JSON_KEY.
   - Non-finite floats: lines with NaN / Infinity / -Infinity assert rejection.
   - Refuse append on corrupted log: calling record_event() or append_event() on corrupted journal
     refuses append with APPEND_REFUSED_CORRUPTED_LOG.
2. Feature 11 (BLOCK-02 Causal Witnesses):
   - Mismatched parent/child endpoints in _seal_names_edge / SealedCausalWitness assert rejection.
   - Wrong relationship label asserts rejection.
   - Digest forgery (caller dict, placeholder digest, mismatched digest, malformed hex) asserts rejection.
   - Cross-language witness compatibility with exact golden vectors matching Rust.
3. Feature 12 (SYS-PCIV-009 Kleene Taint):
   - Reverse edge presentation: [("B", "C"), ("A", "B")] with A initially tainted taints C.
   - Deep linear chain (10 nodes) in reverse order reaches all 10 nodes at fixed point.
   - Shuffled edge orders across 50 permutations assert exact set equality.
   - Quorum policy stress: quorum_k = 2 verified across single-layer and multi-layer cascades.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_prompt_civilization.tests.lineage_witness_fixtures import witnessed_edges
import hashlib
import json
import random
from pathlib import Path

import pytest

from omega_engine_prompt_civilization.domain.causal_witness import (
    PLACEHOLDER_WITNESS,
    SealedCausalWitness,
    seal_lineage_witness,
)
from omega_engine_prompt_civilization.infrastructure.persistence import (
    GENESIS_PREV_SHA256,
    VerifiedProjectionEngineV1,
    compute_event_sha256,
)
from omega_engine_prompt_civilization.use_cases.genealogy import (
    LineageGraphV1,
    RelationshipType,
    _seal_names_edge,
)
from omega_engine_prompt_civilization.use_cases.immunity import (
    FixedPointLineageTaintEngineV1,
)

# ==============================================================================
# Feature 10 (SYS-PCIV-008): Persistence & Crash Recovery Adversarial Challenges
# ==============================================================================


class TestFeature10TamperedJournalAttack:
    """Adversarial Challenge: Modifying journal event payloads at arbitrary positions."""

    def test_tampered_payload_event_0_disk(self, tmp_path: Path) -> None:
        """Modifying payload of event 0 on disk triggers EVENT_DIGEST_TAMPERED at count 0."""
        log_path = tmp_path / "tampered_e0.jsonl"
        engine = VerifiedProjectionEngineV1(log_path)
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"score": 100})
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"score": 90})
        engine.append_event(prompt_id="p2", kind="ExecutionPass", payload={"score": 80})

        # Tamper payload of event 0 on disk
        lines = log_path.read_text(encoding="utf-8").splitlines()
        e0 = json.loads(lines[0])
        e0["payload"] = {"score": 999, "tampered": True}
        lines[0] = json.dumps(e0, sort_keys=True, separators=(",", ":"))
        log_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "EVENT_DIGEST_TAMPERED"
        assert recovered.verified_event_count == 0
        assert "p0" not in recovered

    def test_tampered_payload_event_1_disk(self, tmp_path: Path) -> None:
        """Modifying payload of event 1 on disk triggers EVENT_DIGEST_TAMPERED at count 1."""
        log_path = tmp_path / "tampered_e1.jsonl"
        engine = VerifiedProjectionEngineV1(log_path)
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"score": 100})
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"score": 90})
        engine.append_event(prompt_id="p2", kind="ExecutionPass", payload={"score": 80})

        # Tamper payload of event 1 on disk
        lines = log_path.read_text(encoding="utf-8").splitlines()
        e1 = json.loads(lines[1])
        e1["payload"] = {"injected": "malicious"}
        lines[1] = json.dumps(e1, sort_keys=True, separators=(",", ":"))
        log_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "EVENT_DIGEST_TAMPERED"
        assert recovered.verified_event_count == 1

    def test_tampered_payload_in_memory_engine(self) -> None:
        """Tampering in-memory event records triggers EVENT_DIGEST_TAMPERED."""
        engine = VerifiedProjectionEngineV1()
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"val": 1})
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"val": 2})

        # Directly mutate in-memory list
        engine.events[0]["payload"] = {"val": 999}
        recovered = engine.recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "EVENT_DIGEST_TAMPERED"
        assert recovered.verified_event_count == 0


class TestFeature10BrokenHashChain:
    """Adversarial Challenge: Modifying prev_sha256 to break cryptographic hash chaining."""

    def test_broken_hash_chain_at_record_2(self, tmp_path: Path) -> None:
        """Altering prev_sha256 in record 2 triggers HASH_CHAIN_MISMATCH at verified count 2."""
        log_path = tmp_path / "broken_chain.jsonl"
        engine = VerifiedProjectionEngineV1(log_path)
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"trial": 1})
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"trial": 2})
        engine.append_event(prompt_id="p2", kind="ExecutionPass", payload={"trial": 3})

        # Corrupt record 2's prev_sha256
        lines = log_path.read_text(encoding="utf-8").splitlines()
        rec2 = json.loads(lines[2])
        rec2["prev_sha256"] = "f" * 64
        # Even if attacker recomputes event_sha256 for record 2 with the forged prev_sha256:
        rec2["event_sha256"] = compute_event_sha256(
            seq=2,
            prompt_id="p2",
            kind="ExecutionPass",
            payload=rec2["payload"],
            prev_sha256=rec2["prev_sha256"],
        )
        lines[2] = json.dumps(rec2, sort_keys=True, separators=(",", ":"))
        log_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "HASH_CHAIN_MISMATCH"
        assert recovered.verified_event_count == 2
        # Fail-closed: corrupted journal exposes empty projections dict
        assert len(recovered) == 0
        assert "p0" not in recovered

    def test_broken_genesis_prev_sha256(self, tmp_path: Path) -> None:
        """Event 0 with non-genesis prev_sha256 triggers HASH_CHAIN_MISMATCH at count 0."""
        log_path = tmp_path / "bad_genesis.jsonl"
        bad_line = json.dumps({
            "seq": 0,
            "prompt_id": "p0",
            "kind": "ExecutionPass",
            "payload": {},
            "prev_sha256": "1" * 64,
            "event_sha256": "0" * 64,
        }) + "\n"
        log_path.write_text(bad_line, encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "HASH_CHAIN_MISMATCH"
        assert recovered.verified_event_count == 0


class TestFeature10SequenceGap:
    """Adversarial Challenge: Deleting or re-sequencing records to inject gaps."""

    def test_sequence_gap_delete_record_1(self, tmp_path: Path) -> None:
        """Deleting record 1 triggers SEQUENCE_GAP at index 1."""
        log_path = tmp_path / "gap.jsonl"
        engine = VerifiedProjectionEngineV1(log_path)
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"v": 0})
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"v": 1})
        engine.append_event(prompt_id="p2", kind="ExecutionPass", payload={"v": 2})

        # Remove line 1 (seq=1)
        lines = log_path.read_text(encoding="utf-8").splitlines()
        kept_lines = [lines[0], lines[2]]
        log_path.write_text("\n".join(kept_lines) + "\n", encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "SEQUENCE_GAP"
        assert recovered.verified_event_count == 1

    def test_sequence_starts_at_non_zero(self, tmp_path: Path) -> None:
        """Journal starting at seq=1 triggers SEQUENCE_GAP at count 0."""
        log_path = tmp_path / "start_gap.jsonl"
        line = json.dumps({
            "seq": 1,
            "prompt_id": "p1",
            "kind": "ExecutionPass",
            "payload": {},
            "prev_sha256": GENESIS_PREV_SHA256,
            "event_sha256": "abc",
        }) + "\n"
        log_path.write_text(line, encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "SEQUENCE_GAP"
        assert recovered.verified_event_count == 0


class TestFeature10TruncatedCrashTail:
    """Adversarial Challenge: Incomplete JSON tail caused by crash during write."""

    def test_truncated_json_tail(self, tmp_path: Path) -> None:
        """Partial JSON line appended at crash site triggers TRUNCATED_JSON_RECORD."""
        log_path = tmp_path / "truncated.jsonl"
        engine = VerifiedProjectionEngineV1(log_path)
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={})
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={})

        # Append partial JSON line
        with log_path.open("a", encoding="utf-8") as f:
            f.write('{"seq": 2, "prompt_id": "p')

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "TRUNCATED_JSON_RECORD"
        assert recovered.verified_event_count == 2

    def test_truncated_record_missing_fields(self, tmp_path: Path) -> None:
        """Record missing required fields triggers TRUNCATED_JSON_RECORD."""
        log_path = tmp_path / "missing_fields.jsonl"
        raw_line = json.dumps({"seq": 0, "prompt_id": "p0"}) + "\n"
        log_path.write_text(raw_line, encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "TRUNCATED_JSON_RECORD"


class TestFeature10DuplicateKeySmuggling:
    """Adversarial Challenge: JSON lines with duplicate keys attempting parser confusion."""

    def test_duplicate_key_top_level(self, tmp_path: Path) -> None:
        """Duplicate top-level key triggers DUPLICATE_JSON_KEY."""
        log_path = tmp_path / "dup_top.jsonl"
        raw = '{"seq": 0, "seq": 1, "prompt_id": "p0", "kind": "ExecutionPass", "payload": {}, "prev_sha256": "' + GENESIS_PREV_SHA256 + '", "event_sha256": "xxx"}\n'
        log_path.write_text(raw, encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "DUPLICATE_JSON_KEY"

    def test_duplicate_key_nested_payload(self, tmp_path: Path) -> None:
        """Duplicate key inside nested payload object triggers DUPLICATE_JSON_KEY."""
        log_path = tmp_path / "dup_nested.jsonl"
        raw = '{"seq": 0, "prompt_id": "p0", "kind": "ExecutionPass", "payload": {"k": 1, "k": 2}, "prev_sha256": "' + GENESIS_PREV_SHA256 + '", "event_sha256": "xxx"}\n'
        log_path.write_text(raw, encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "DUPLICATE_JSON_KEY"


class TestFeature10NonFiniteFloats:
    """Adversarial Challenge: Crafting lines with non-finite floats (NaN, Infinity)."""

    @pytest.mark.parametrize("constant_str", ["NaN", "Infinity", "-Infinity"])
    def test_non_finite_float_rejected_on_recovery(self, tmp_path: Path, constant_str: str) -> None:
        """Lines containing NaN or Infinity fail parsing and are refused on recovery."""
        log_path = tmp_path / f"float_{constant_str}.jsonl"
        raw = f'{{"seq": 0, "prompt_id": "p0", "kind": "ExecutionPass", "payload": {{"val": {constant_str}}}, "prev_sha256": "{GENESIS_PREV_SHA256}", "event_sha256": "xxx"}}\n'
        log_path.write_text(raw, encoding="utf-8")

        recovered = VerifiedProjectionEngineV1(log_path).recover_from_crash()
        assert recovered.is_consistent is False
        assert recovered.corruption_code == "TRUNCATED_JSON_RECORD"

    def test_compute_event_sha256_refuses_nan_and_inf(self) -> None:
        """compute_event_sha256 with NaN or Inf raises ValueError due to allow_nan=False."""
        with pytest.raises(ValueError, match="Out of range float values are not JSON compliant"):
            compute_event_sha256(
                seq=0,
                prompt_id="p0",
                kind="ExecutionPass",
                payload={"val": float("nan")},
                prev_sha256=GENESIS_PREV_SHA256,
            )
        with pytest.raises(ValueError, match="Out of range float values are not JSON compliant"):
            compute_event_sha256(
                seq=0,
                prompt_id="p0",
                kind="ExecutionPass",
                payload={"val": float("inf")},
                prev_sha256=GENESIS_PREV_SHA256,
            )


class TestFeature10RefuseAppendOnCorruptedLog:
    """Adversarial Challenge: Attempting to append onto corrupted journal must be refused."""

    def test_append_refused_on_disk_gap(self, tmp_path: Path) -> None:
        """append_event() and record_event() fail-close if disk journal is corrupted."""
        log_path = tmp_path / "corrupted_append.jsonl"
        engine = VerifiedProjectionEngineV1(log_path)
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"v": 0})
        engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"v": 1})

        # Inject sequence gap by modifying line 1
        lines = log_path.read_text(encoding="utf-8").splitlines()
        e1 = json.loads(lines[1])
        e1["seq"] = 99
        lines[1] = json.dumps(e1, sort_keys=True, separators=(",", ":"))
        log_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        # Attempt to append onto corrupted journal
        with pytest.raises(ValueError, match="APPEND_REFUSED_CORRUPTED_LOG"):
            engine.append_event(prompt_id="p_new", kind="ExecutionPass", payload={})

        with pytest.raises(ValueError, match="APPEND_REFUSED_CORRUPTED_LOG"):
            engine.record_event({"prompt_id": "p_new", "kind": "ExecutionPass", "payload": {}})

    def test_append_refused_on_in_memory_corruption(self) -> None:
        """append_event() fails-close if in-memory event list was tampered."""
        engine = VerifiedProjectionEngineV1()
        engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"v": 0})

        # Tamper in-memory record
        engine.events[0]["payload"] = {"tampered": True}

        with pytest.raises(ValueError, match="APPEND_REFUSED_CORRUPTED_LOG"):
            engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={})


# ==============================================================================
# Feature 11 (BLOCK-02): Causal Witnesses Adversarial Challenges
# ==============================================================================


class TestFeature11EndpointMismatches:
    """Adversarial Challenge: Endpoint tampering in SealedCausalWitness and _seal_names_edge."""

    def test_mismatched_parent_endpoint_refused(self) -> None:
        """Witness sealed for (parent_A, child_B) is refused if applied to (parent_X, child_B)."""
        witness = seal_lineage_witness("parent_A", "child_B", RelationshipType.DIRECT_MUTATION)
        assert _seal_names_edge(witness, "parent_A", "child_B", "DirectMutation") is True
        assert _seal_names_edge(witness, "parent_X", "child_B", "DirectMutation") is False

        graph = LineageGraphV1()
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: witness seal does not name this parent and child"):
            graph.add_edge("parent_X", "child_B", RelationshipType.DIRECT_MUTATION, witness_receipt=witness)

    def test_mismatched_child_endpoint_refused(self) -> None:
        """Witness sealed for (parent_A, child_B) is refused if applied to (parent_A, child_Y)."""
        witness = seal_lineage_witness("parent_A", "child_B", RelationshipType.DIRECT_MUTATION)
        assert _seal_names_edge(witness, "parent_A", "child_Y", "DirectMutation") is False

        graph = LineageGraphV1()
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: witness seal does not name this parent and child"):
            graph.add_edge("parent_A", "child_Y", RelationshipType.DIRECT_MUTATION, witness_receipt=witness)


class TestFeature11WrongRelationshipLabel:
    """Adversarial Challenge: Relationship label tampering or mismatch."""

    def test_mismatched_relationship_type_refused(self) -> None:
        """Witness sealed for DirectMutation is refused when edge declares Repair."""
        witness = seal_lineage_witness("p", "c", RelationshipType.DIRECT_MUTATION)
        assert _seal_names_edge(witness, "p", "c", RelationshipType.DIRECT_MUTATION) is True
        assert _seal_names_edge(witness, "p", "c", RelationshipType.REPAIR) is False
        assert _seal_names_edge(witness, "p", "c", RelationshipType.RETRY) is False

        graph = LineageGraphV1()
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: witness seal does not name this parent and child"):
            graph.add_edge("p", "c", RelationshipType.REPAIR, witness_receipt=witness)

    def test_unauthorized_relationship_label_refused(self) -> None:
        """Unrecognized relationship label is rejected at admission."""
        witness = seal_lineage_witness("p", "c", "DirectMutation")
        graph = LineageGraphV1()
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: relationship 'FORGED_RELATION' is not an authorized causal relation"):
            graph.add_edge("p", "c", "FORGED_RELATION", witness_receipt=witness)


class TestFeature11DigestForgery:
    """Adversarial Challenge: Forging or spoofing witness receipts."""

    def test_caller_dict_is_not_causal_witness(self) -> None:
        """Passing raw dict instead of SealedCausalWitness is refused fail-closed."""
        raw_dict = {
            "receipt_sha256": "sha256:22bc5a59949d31d433f5ee6ce245db9eb59cbc0d304c6534ecb496287a583e0f",
            "canonical_body": '["omega.lineage.edge.v1","p0","c1","DirectMutation"]',
        }
        graph = LineageGraphV1()
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: a caller dict is not a causal witness"):
            graph.add_edge("p0", "c1", RelationshipType.DIRECT_MUTATION, witness_receipt=raw_dict)  # type: ignore[arg-type]

    def test_placeholder_digest_refused(self) -> None:
        """Placeholder witness digest is refused."""
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: witness digest is not a sealed sha256"):
            SealedCausalWitness(
                receipt_sha256=PLACEHOLDER_WITNESS,
                canonical_body='["omega.lineage.edge.v1","p","c","DirectMutation"]',
            )

    def test_mismatched_sha256_refused(self) -> None:
        """Fabricated SHA-256 not matching body is refused during witness construction."""
        body = '["omega.lineage.edge.v1","p","c","DirectMutation"]'
        fake_digest = "sha256:" + "0" * 64
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: witness digest does not match its body"):
            SealedCausalWitness(receipt_sha256=fake_digest, canonical_body=body)

    def test_uppercase_hex_digest_refused(self) -> None:
        """Upper-case hex characters are refused (canonical lower-case required)."""
        body = '["omega.lineage.edge.v1","p","c","DirectMutation"]'
        digest = "sha256:" + hashlib.sha256(body.encode("utf-8")).hexdigest().upper()
        with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED: witness digest is not a sealed sha256"):
            SealedCausalWitness(receipt_sha256=digest, canonical_body=body)


class TestFeature11CrossLanguageWitnessParity:
    """Adversarial Challenge: Golden vectors between Python and Rust SealedCausalWitness."""

    @pytest.mark.parametrize(
        ("parent_id", "child_id", "rel", "expected_digest"),
        [
            ("p0", "c1", "DirectMutation", "sha256:22bc5a59949d31d433f5ee6ce245db9eb59cbc0d304c6534ecb496287a583e0f"),
            ("alpha", "beta", "Repair", "sha256:71b64981b5de918a36fe2d3568e3ab4e7d2475b83869b211e72d97b70b84756d"),
            ("parent_root", "child_leaf", "Retry", "sha256:1a945cfcb19f9d7e53235a3d0f04a31f6911d82c21c749d9ac66762ffafcc486"),
            ("urn:omega:p1", "urn:omega:c2", "DirectMutation", "sha256:4dad7dedd7adb1238b05f43f23fdf0b894e1a61da6c66a6236163358aad1c6eb"),
            ("genome_0a7c69d", "genome_f12df65", "Repair", "sha256:2e60e3cbff2d8161f10d4f3f21119c31f2c97a7c74d46e3dad152d895114f952"),
        ],
    )
    def test_cross_language_golden_vectors(
        self, parent_id: str, child_id: str, rel: str, expected_digest: str
    ) -> None:
        """Verify Python witness body and digest match Rust serialization identically."""
        expected_body = json.dumps(["omega.lineage.edge.v1", parent_id, child_id, rel], separators=(",", ":"))
        recomputed_sha = "sha256:" + hashlib.sha256(expected_body.encode("utf-8")).hexdigest()
        assert recomputed_sha == expected_digest

        receipt = seal_lineage_witness(parent_id, child_id, rel)
        assert receipt.canonical_body == expected_body
        assert receipt.receipt_sha256 == expected_digest


# ==============================================================================
# Feature 12 (SYS-PCIV-009): Kleene Taint Adversarial Challenges
# ==============================================================================


class TestFeature12ReverseEdgePresentation:
    """Adversarial Challenge: Reverse presentation order forces multiple fixed-point rounds."""

    def test_reverse_two_hop_taint(self) -> None:
        """[('B', 'C'), ('A', 'B')] with initial tainted={'A'} taints both B and C."""
        edges = [("B", "C"), ("A", "B")]
        engine = FixedPointLineageTaintEngineV1(initial_tainted=["A"])
        tainted = engine.propagate_taint(witnessed_edges(edges))
        assert tainted == frozenset({"A", "B", "C"})

    def test_contrast_with_single_pass_naive_propagation(self) -> None:
        """Demonstrate that a naive single pass over reversed edges fails without fixed point."""
        edges = [("B", "C"), ("A", "B")]
        # Naive single pass:
        naive_tainted = {"A"}
        for u, v in edges:
            if u in naive_tainted:
                naive_tainted.add(v)
        # In naive single-pass, ('B', 'C') was checked before 'B' was tainted, so 'C' is missed:
        assert naive_tainted == {"A", "B"}
        assert "C" not in naive_tainted

        # FixedPointLineageTaintEngineV1 achieves complete least fixed point:
        full_tainted = FixedPointLineageTaintEngineV1(initial_tainted=["A"]).propagate_taint(witnessed_edges(edges))
        assert full_tainted == frozenset({"A", "B", "C"})


class TestFeature12DeepLinearChainReverseOrder:
    """Adversarial Challenge: Deep 10-node chain presented in exact reverse order."""

    def test_deep_10_node_linear_chain_reverse(self) -> None:
        """10 nodes in reverse order requires 9 rounds of propagation to reach fixed point."""
        nodes = [f"n{i}" for i in range(10)]
        forward_edges = [(nodes[i], nodes[i + 1]) for i in range(9)]
        reverse_edges = list(reversed(forward_edges))

        engine = FixedPointLineageTaintEngineV1(initial_tainted=["n0"])
        tainted = engine.propagate_taint(witnessed_edges(reverse_edges))
        assert tainted == frozenset(nodes)

    def test_midpoint_taint_reverse_chain(self) -> None:
        """Tainting midpoint n5 taints n5..n9 and leaves n0..n4 clean."""
        nodes = [f"n{i}" for i in range(10)]
        reverse_edges = list(reversed([(nodes[i], nodes[i + 1]) for i in range(9)]))

        engine = FixedPointLineageTaintEngineV1(initial_tainted=["n5"])
        tainted = engine.propagate_taint(witnessed_edges(reverse_edges))
        expected = frozenset({f"n{i}" for i in range(5, 10)})
        assert tainted == expected


class TestFeature12ShuffledEdgeOrders:
    """Adversarial Challenge: Arbitrary permutations of non-trivial DAG edge presentations."""

    def test_50_shuffled_permutations_identical_set(self) -> None:
        """Diamond DAG tainted set is identical across 50 distinct random edge permutations."""
        # Non-trivial DAG with multiple branches, diamond convergence, and sinks
        canonical_edges = [
            ("root", "a1"),
            ("root", "a2"),
            ("root", "a3"),
            ("a1", "b1"),
            ("a2", "b2"),
            ("b1", "diamond"),
            ("b2", "diamond"),
            ("a3", "diamond"),
            ("diamond", "sink1"),
            ("diamond", "sink2"),
        ]
        expected_tainted = frozenset({
            "root", "a1", "a2", "a3", "b1", "b2", "diamond", "sink1", "sink2"
        })

        rng = random.Random(42)
        for _ in range(50):
            shuffled = list(canonical_edges)
            rng.shuffle(shuffled)
            engine = FixedPointLineageTaintEngineV1(initial_tainted=["root"])
            result = engine.propagate_taint(witnessed_edges(shuffled))
            assert result == expected_tainted


class TestFeature12QuorumPolicyStress:
    """Adversarial Challenge: Quorum threshold policy (quorum_k = 2)."""

    def test_single_layer_quorum_threshold(self) -> None:
        """Child node C taints if and only if >= 2 parents are tainted."""
        edges = [("P1", "C"), ("P2", "C"), ("P3", "C")]

        # 0 parents tainted
        t0 = FixedPointLineageTaintEngineV1(policy_rule="QUORUM", quorum_k=2).propagate_taint(witnessed_edges(edges))
        assert "C" not in t0

        # 1 parent tainted -> does not taint C
        t1 = FixedPointLineageTaintEngineV1(
            policy_rule="QUORUM", quorum_k=2, initial_tainted=["P1"]
        ).propagate_taint(witnessed_edges(edges))
        assert t1 == frozenset({"P1"})

        # 2 parents tainted -> C taints
        t2 = FixedPointLineageTaintEngineV1(
            policy_rule="QUORUM", quorum_k=2, initial_tainted=["P1", "P2"]
        ).propagate_taint(witnessed_edges(edges))
        assert t2 == frozenset({"P1", "P2", "C"})

        # 3 parents tainted -> C taints
        t3 = FixedPointLineageTaintEngineV1(
            policy_rule="QUORUM", quorum_k=2, initial_tainted=["P1", "P2", "P3"]
        ).propagate_taint(witnessed_edges(edges))
        assert t3 == frozenset({"P1", "P2", "P3", "C"})

    def test_multi_layer_quorum_cascade_and_order_invariance(self) -> None:
        """Two-tier quorum network (quorum_k=2):
        Parents of X: A, B
        Parents of Y: C, D
        Parents of Z: X, Y
        """
        edges = [
            ("X", "Z"),
            ("Y", "Z"),
            ("A", "X"),
            ("B", "X"),
            ("C", "Y"),
            ("D", "Y"),
        ]

        # Case 1: Only {A, B} tainted -> X taints (2/2), but Y has 0, Z has 1 (X) < 2 -> Z clean
        t_ab = FixedPointLineageTaintEngineV1(
            policy_rule="QUORUM", quorum_k=2, initial_tainted=["A", "B"]
        ).propagate_taint(witnessed_edges(edges))
        assert t_ab == frozenset({"A", "B", "X"})

        # Case 2: {A, C} tainted -> X has 1 < 2, Y has 1 < 2 -> neither taints
        t_ac = FixedPointLineageTaintEngineV1(
            policy_rule="QUORUM", quorum_k=2, initial_tainted=["A", "C"]
        ).propagate_taint(witnessed_edges(edges))
        assert t_ac == frozenset({"A", "C"})

        # Case 3: All 4 parents {A, B, C, D} tainted -> X and Y taint, triggering Z in next round
        t_all = FixedPointLineageTaintEngineV1(
            policy_rule="QUORUM", quorum_k=2, initial_tainted=["A", "B", "C", "D"]
        ).propagate_taint(witnessed_edges(edges))
        assert t_all == frozenset({"A", "B", "C", "D", "X", "Y", "Z"})

        # Order invariance under 20 shuffled edge lists:
        rng = random.Random(1337)
        for _ in range(20):
            shuffled = list(edges)
            rng.shuffle(shuffled)
            res = FixedPointLineageTaintEngineV1(
                policy_rule="QUORUM", quorum_k=2, initial_tainted=["A", "B", "C", "D"]
            ).propagate_taint(witnessed_edges(shuffled))
            assert res == frozenset({"A", "B", "C", "D", "X", "Y", "Z"})

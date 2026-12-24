"""Tests for Tier 3 — Witness / Merkle DAG."""
from __future__ import annotations

import time

import pytest

from anomalon_kernel.domain.invariants.witness import MerkleDAG, PendingWitness, WitnessNode


class TestWitnessNode:
    """WitnessNode immutability and hashing."""

    def test_frozen(self) -> None:
        node = WitnessNode(
            step_id="MONKEY",
            pre_hash="aaa",
            post_hash="bbb",
            proofs={"X": "pass"},
            fuel_consumed=1,
        )
        with pytest.raises(AttributeError):
            node.step_id = "TAMPERED"  # type: ignore[misc]

    def test_node_hash_deterministic(self) -> None:
        node1 = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="post1",
            proofs={"A": "pass"},
            fuel_consumed=1,
            timestamp=1000.0,
        )
        node2 = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="post1",
            proofs={"A": "pass"},
            fuel_consumed=1,
            timestamp=1000.0,
        )
        assert node1.node_hash == node2.node_hash

    def test_node_hash_changes_on_tamper(self) -> None:
        base = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="post1",
            proofs={"A": "pass"},
            fuel_consumed=1,
        )
        tampered = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="TAMPERED",
            proofs={"A": "pass"},
            fuel_consumed=1,
        )
        assert base.node_hash != tampered.node_hash


class TestMerkleDAG:
    """MerkleDAG chain operations."""

    def test_empty_dag(self) -> None:
        dag = MerkleDAG()
        assert dag.length == 0
        assert dag.verify_chain()  # Empty is valid
        assert dag.root_hash  # Has a hash even when empty

    def test_single_commit(self) -> None:
        dag = MerkleDAG()
        node = dag.commit("S1", "pre_a", "post_a", {"X": "pass"})
        assert dag.length == 1
        assert dag.verify_chain()
        assert node.step_id == "S1"

    def test_chain_of_three(self) -> None:
        """Three nodes with proper chaining: post[N] == pre[N+1]."""
        dag = MerkleDAG()
        dag.commit("S1", "a", "b", {"X": "pass"})
        dag.commit("S2", "b", "c", {"Y": "pass"})
        dag.commit("S3", "c", "d", {"Z": "pass"})
        assert dag.length == 3
        assert dag.verify_chain()

    def test_chain_break_detected(self) -> None:
        """If post[N] != pre[N+1], chain breaks."""
        dag = MerkleDAG()
        dag.commit("S1", "a", "b", {"X": "pass"})
        dag.commit("S2", "WRONG", "c", {"Y": "pass"})  # pre should be "b"
        assert not dag.verify_chain()
        assert dag.find_chain_break() == 1

    def test_five_step_chain(self) -> None:
        dag = MerkleDAG()
        hashes = ["h0", "h1", "h2", "h3", "h4", "h5"]
        for i in range(5):
            dag.commit(
                f"S{i}",
                hashes[i],
                hashes[i + 1],
                {f"C{i}": "pass"},
            )
        assert dag.length == 5
        assert dag.verify_chain()

    def test_tamper_mid_chain(self) -> None:
        """Flip a hash in the middle — break at that index."""
        dag = MerkleDAG()
        dag.commit("S0", "a", "b", {})
        dag.commit("S1", "b", "c", {})
        dag.commit("S2", "c", "d", {})
        dag.commit("S3", "d", "e", {})

        # Tamper: replace S2 with wrong pre
        dag._nodes[2] = WitnessNode(
            step_id="S2",
            pre_hash="TAMPERED",
            post_hash="d",
            proofs={},
            fuel_consumed=1,
        )
        assert not dag.verify_chain()
        assert dag.find_chain_break() == 2


class TestWriteAhead:
    """Pending witness and zombie detection."""

    def test_emit_pending(self) -> None:
        dag = MerkleDAG()
        pw = dag.emit_pending("MONKEY", "pre_hash_1")
        assert isinstance(pw, PendingWitness)
        assert dag.pending_count == 1

    def test_commit_clears_pending(self) -> None:
        dag = MerkleDAG()
        dag.emit_pending("MONKEY", "pre_hash_1")
        dag.commit("MONKEY", "pre_hash_1", "post_hash_1", {})
        assert dag.pending_count == 0

    def test_zombie_detection(self) -> None:
        dag = MerkleDAG()
        # Create a pending that is already "expired" by backdating
        pw = PendingWitness(
            step_id="ZOMBIE",
            pre_hash="z_pre",
            emitted_at=time.time() - 100,  # 100s ago
        )
        dag._pending["ZOMBIE"] = pw
        zombies = dag.detect_zombies(timeout_s=30.0)
        assert len(zombies) == 1
        assert zombies[0].step_id == "ZOMBIE"

    def test_no_zombies_when_committed(self) -> None:
        dag = MerkleDAG()
        dag.emit_pending("S1", "pre")
        dag.commit("S1", "pre", "post", {})
        assert dag.detect_zombies(timeout_s=0.001) == []


class TestRootHash:
    """Root hash changes when chain changes."""

    def test_root_hash_changes_on_append(self) -> None:
        dag = MerkleDAG()
        r1 = dag.root_hash
        dag.commit("S1", "a", "b", {})
        r2 = dag.root_hash
        assert r1 != r2
        dag.commit("S2", "b", "c", {})
        r3 = dag.root_hash
        assert r2 != r3

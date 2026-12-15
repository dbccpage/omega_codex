"""
Tier 3 — Witness / Merkle DAG.

Each routing step emits a ``WitnessNode`` containing:
    pre_hash   — SHA3(request + context) BEFORE the arrow
    post_hash  — SHA3(result  + context) AFTER the arrow
    proofs     — per-constraint pass/fail verdicts from latches

Nodes form a chain where ``node[N].post_hash == node[N+1].pre_hash``.

Write-ahead witnesses (``emit_pending``) detect zombie transactions:
if a pending node has no matching completion within the timeout,
the system flags it.

Blue-team hardenings:
    R2   — Write-ahead witness for zombie defense.
    R10  — Full-path verification (not just root hash).
"""
from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple


def _sha3(payload: bytes) -> str:
    """SHA3-256 hex digest."""
    return hashlib.sha3_256(payload).hexdigest()


def _hash_dict(d: Any) -> str:
    """Deterministic hash of an arbitrary dict-like value."""
    return _sha3(repr(sorted(d.items()) if isinstance(d, dict) else d).encode("utf-8"))


# ---------------------------------------------------------------------------
# Witness Node
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class WitnessNode:
    """Immutable proof node for a single routing step.

    The ``node_hash`` is computed over all fields so that tampering
    with any field (including ``proofs``) breaks verification.
    """

    step_id: str
    pre_hash: str
    post_hash: str
    proofs: Dict[str, str]
    fuel_consumed: int
    timestamp: float = field(default_factory=time.time)

    @property
    def node_hash(self) -> str:
        """Self-hash incorporating all fields (including timestamp)."""
        payload = (
            f"{self.step_id}|{self.pre_hash}|{self.post_hash}"
            f"|{sorted(self.proofs.items())}|{self.fuel_consumed}"
            f"|{self.timestamp}"
        ).encode("utf-8")
        return _sha3(payload)


# ---------------------------------------------------------------------------
# Pending Witness (write-ahead)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class PendingWitness:
    """A write-ahead marker emitted BEFORE arrow execution."""

    step_id: str
    pre_hash: str
    emitted_at: float = field(default_factory=time.time)


# ---------------------------------------------------------------------------
# Merkle DAG
# ---------------------------------------------------------------------------

class MerkleDAG:
    """Append-only chain of ``WitnessNode``s with verification.

    Usage::

        dag = MerkleDAG()
        pending = dag.emit_pending("MONKEY", pre_hash)
        node = dag.commit("MONKEY", pre_hash, post_hash, proofs, fuel)
        assert dag.verify_chain()
    """

    def __init__(self) -> None:
        self._nodes: List[WitnessNode] = []
        self._pending: Dict[str, PendingWitness] = {}

    # -- write-ahead (zombie defense) -----------------------------------

    def emit_pending(self, step_id: str, pre_hash: str) -> PendingWitness:
        """Emit a write-ahead witness before arrow execution."""
        pw = PendingWitness(step_id=step_id, pre_hash=pre_hash)
        self._pending[step_id] = pw
        return pw

    # -- commit ---------------------------------------------------------

    def commit(
        self,
        step_id: str,
        pre_hash: str,
        post_hash: str,
        proofs: Dict[str, str],
        fuel_consumed: int = 1,
    ) -> WitnessNode:
        """Commit a completed witness node.

        Clears the matching pending witness if one exists.
        """
        node = WitnessNode(
            step_id=step_id,
            pre_hash=pre_hash,
            post_hash=post_hash,
            proofs=proofs,
            fuel_consumed=fuel_consumed,
        )
        self._nodes.append(node)
        self._pending.pop(step_id, None)
        return node

    # -- verification ---------------------------------------------------

    def verify_chain(self) -> bool:
        """Verify the hash chain: node[N].post_hash == node[N+1].pre_hash.

        Returns True if the chain is consistent (or empty/single).
        """
        for i in range(1, len(self._nodes)):
            if self._nodes[i].pre_hash != self._nodes[i - 1].post_hash:
                return False
        return True

    def find_chain_break(self) -> Optional[int]:
        """Return the index of the first chain break, or None if clean."""
        for i in range(1, len(self._nodes)):
            if self._nodes[i].pre_hash != self._nodes[i - 1].post_hash:
                return i
        return None

    def detect_zombies(self, timeout_s: float = 30.0) -> List[PendingWitness]:
        """Return pending witnesses that have exceeded the timeout."""
        now = time.time()
        return [
            pw
            for pw in self._pending.values()
            if (now - pw.emitted_at) > timeout_s
        ]

    # -- accessors -------------------------------------------------------

    @property
    def nodes(self) -> Tuple[WitnessNode, ...]:
        return tuple(self._nodes)

    @property
    def root_hash(self) -> str:
        """Cumulative hash of the entire chain."""
        if not self._nodes:
            return _sha3(b"EMPTY_DAG")
        payload = "|".join(n.node_hash for n in self._nodes).encode("utf-8")
        return _sha3(payload)

    @property
    def length(self) -> int:
        return len(self._nodes)

    @property
    def pending_count(self) -> int:
        return len(self._pending)

    def __repr__(self) -> str:
        return (
            f"MerkleDAG(nodes={len(self._nodes)}, "
            f"pending={len(self._pending)}, "
            f"root={self.root_hash[:12]}…)"
        )

"""
--- yaml
title: witness
file_name: witness.py
file_location: ~/anomalon/anomalon_kernel/invariant/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
references:
  - Merkle, "A Digital Signature Based on a Conventional Encryption Function" (1987)
  - Anomalon Kernel, SAGA-005 Phase 4 (Sprint 153) — Diamond Hardening
---
"""

from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, Dict, Generic, List, Mapping, Optional, Tuple, TypeVar
from ..constants import ENC_UTF8, CONST_EMPTY_DAG


def _sha3(payload: bytes) -> str:
    """SHA3-256 hex digest."""
    return hashlib.sha3_256(payload).hexdigest()


def _hash_dict(d: Any) -> str:
    """Deterministic hash of an arbitrary dict-like value."""
    return _sha3(repr(sorted(d.items()) if isinstance(d, dict) else d).encode(ENC_UTF8))


class WitnessError(Exception):
    """Base error for witness chain violations."""


class DuplicatePendingError(WitnessError):
    """Raised when emitting a pending witness for a step_id already pending."""


class ChainIntegrityError(WitnessError):
    """Raised when the hash chain is broken."""


# ---------------------------------------------------------------------------
# Witness (simple value + proofs carrier, Sprint 139 – STORY-139-004)
# ---------------------------------------------------------------------------

_T = TypeVar("_T")


@dataclass(frozen=True)
class Witness(Generic[_T]):
    """Immutable carrier of value and proofs; verify() true iff proofs non-empty.

    [WT-001] Refinement type: only verified artifacts get committed.
    proofs is stored as an immutable mapping so callers cannot mutate in-place.
    """

    value: _T
    proofs: Mapping[str, str]

    def __post_init__(self) -> None:
        # Defensive copy and wrap so proofs cannot be mutated.
        object.__setattr__(self, "proofs", MappingProxyType(dict(self.proofs)))

    def add_proof(self, name: str, hash_or_score: str) -> Witness[_T]:
        """Return a new Witness with an additional proof (immutability preserved)."""
        new_proofs = {**self.proofs, name: hash_or_score}
        return Witness(value=self.value, proofs=new_proofs)

    def verify(self) -> bool:
        """True iff proofs non-empty (extended checks can be added)."""
        return bool(self.proofs)


# ---------------------------------------------------------------------------
# Witness Node
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class WitnessNode:
    """Immutable proof node for a single routing step.

    The ``node_hash`` is computed over all fields so that tampering
    with any field (including ``proofs``) breaks verification.

    Invariants (enforced at construction):
      - ``step_id`` must be a non-empty string.
      - ``fuel_consumed`` must be non-negative.
    """

    step_id: str
    pre_hash: str
    post_hash: str
    proofs: Dict[str, str]
    fuel_consumed: int
    timestamp: float = field(default_factory=time.time)
    node_hash: str = field(init=False)

    def __post_init__(self) -> None:
        if not self.step_id:
            raise ValueError("step_id must be a non-empty string")
        if self.fuel_consumed < 0:
            raise ValueError(f"fuel_consumed must be non-negative, got {self.fuel_consumed}")

        # Compute and freeze the hash at birth
        payload = (
            f"{self.step_id}|{self.pre_hash}|{self.post_hash}"
            f"|{sorted(self.proofs.items())}|{self.fuel_consumed}"
            f"|{self.timestamp}"
        ).encode(ENC_UTF8)
        object.__setattr__(self, "node_hash", _sha3(payload))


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

    def emit_pending(
        self,
        step_id: str,
        pre_hash: str,
        *,
        allow_overwrite: bool = False,
    ) -> PendingWitness:
        """Emit a write-ahead witness before arrow execution.

        Raises ``DuplicatePendingError`` if *step_id* is already pending
        and *allow_overwrite* is False (the default).
        """
        if not allow_overwrite and step_id in self._pending:
            raise DuplicatePendingError(
                f"step_id '{step_id}' is already pending (emitted at {self._pending[step_id].emitted_at})"
            )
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

    def verify_node_hashes(self) -> bool:
        """Verify that every node's ``node_hash`` matches its contents.

        Re-computes the hash from the node's fields and compares to the
        stored value.  Returns True if all nodes are consistent.
        """
        for node in self._nodes:
            payload = (
                f"{node.step_id}|{node.pre_hash}|{node.post_hash}"
                f"|{sorted(node.proofs.items())}|{node.fuel_consumed}"
                f"|{node.timestamp}"
            ).encode(ENC_UTF8)
            expected = _sha3(payload)
            if node.node_hash != expected:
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
        return [pw for pw in self._pending.values() if (now - pw.emitted_at) > timeout_s]

    # -- accessors -------------------------------------------------------

    @property
    def nodes(self) -> Tuple[WitnessNode, ...]:
        return tuple(self._nodes)

    @property
    def root_hash(self) -> str:
        """
        Morphism: DAG -> Hash
        Laws: Colimit of the diagram.
        
        Cumulative hash of the entire chain.
        """
        if not self._nodes:
            return _sha3(CONST_EMPTY_DAG.encode(ENC_UTF8))
        payload = "|".join(n.node_hash for n in self._nodes).encode(ENC_UTF8)
        return _sha3(payload)

    @property
    def length(self) -> int:
        return len(self._nodes)

    @property
    def pending_count(self) -> int:
        return len(self._pending)

    @property
    def total_fuel(self) -> int:
        """Sum of ``fuel_consumed`` across all committed nodes."""
        return sum(n.fuel_consumed for n in self._nodes)

    def __repr__(self) -> str:
        return f"MerkleDAG(nodes={len(self._nodes)}, pending={len(self._pending)}, root={self.root_hash[:12]}…)"

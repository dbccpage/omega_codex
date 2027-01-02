"""Pure domain port for reading and verifying DAG v2 subgraphs and federated locators.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, Protocol, Tuple

from ..models.dag_compile import LocatorHealth


@dataclass(frozen=True)
class DagV2StoreSnapshot:
    """Loaded snapshot of a DAG v2 store (flat or sharded)."""

    workspace_root: str
    snapshot_seq: int
    snapshot_revision: str
    nodes: Dict[str, Dict[str, Any]]
    edges: Dict[str, Dict[str, Any]]
    terms_docs: Dict[str, Dict[str, Any]]
    receipts: Tuple[Dict[str, Any], ...]
    taxonomy_systems: Dict[str, Any]
    evaluated_at_utc: str = "2026-11-25T00:00:00Z"
    terms_catalog: Dict[str, str] = field(default_factory=dict)


@dataclass(frozen=True)
class LocatorCheckResult:
    """Verification outcome for a single federated ArtifactLocator."""

    kind: str
    health: LocatorHealth
    detail: str
    provenance_line: str
    bibtex_entry: str = ""
    lean_theorems: Tuple[str, ...] = field(default_factory=tuple)
    lean_uses_sorry: bool = False
    lean_axioms: Tuple[str, ...] = field(default_factory=tuple)
    receipt_missing_or_blocked: bool = False


class DagV2GraphReaderPort(Protocol):
    """Port for reading a DAG v2 workspace and checking federated artifact locators."""

    def load_store(self) -> DagV2StoreSnapshot: ...

    def verify_locator(
        self,
        locator: Dict[str, Any],
        *,
        node_id: str,
        store: DagV2StoreSnapshot,
    ) -> LocatorCheckResult: ...


__all__ = [
    "DagV2GraphReaderPort",
    "DagV2StoreSnapshot",
    "LocatorCheckResult",
]

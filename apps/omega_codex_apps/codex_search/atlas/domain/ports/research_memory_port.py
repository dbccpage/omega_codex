"""Port protocol for the local Research Memory store."""

from __future__ import annotations

from contextlib import AbstractContextManager
from typing import Any, Callable, Iterable, Protocol

from ..models import ExportSummary
from ..rop import Refusal, Result


class ResearchMemoryStorePort(Protocol):
    """Protocol abstracting snapshot persistence, FTS search, and card lookups."""

    def replace_snapshot(
        self,
        summary: ExportSummary,
        cards_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        sections_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        chunks_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        manifest_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
    ) -> Result[dict[str, Any], Refusal]:
        """Atomically replace all indexed tables for `summary.snapshot_revision` inside a transaction."""
        ...

    def resolve_snapshot(self, requested: str | None = None) -> Result[str, Refusal]:
        """Resolve latest or strictly unique hexadecimal snapshot prefix."""
        ...

    def get_result(
        self, identifier: str, snapshot: str | None = None, follow_discharge: bool = True
    ) -> Result[dict[str, Any], Refusal]:
        """Lookup a ResultCard by exact result_id, code, or Lean theorem name."""
        ...

    def get_card_by_id(self, snapshot: str, result_id: str) -> Result[dict[str, Any] | None, Refusal]:
        """Fetch raw card dict for `(snapshot, result_id)`."""
        ...

    def get_section_by_id(self, snapshot: str, section_id: str) -> Result[dict[str, Any] | None, Refusal]:
        """Fetch raw section dict for `(snapshot, section_id)`."""
        ...

    def get_dependencies(
        self, result_id: str, depth: int = 2, snapshot: str | None = None
    ) -> Result[dict[str, Any], Refusal]:
        """Traverse incoming dependencies and discharge links up to `depth`."""
        ...

    def iter_result_cards(self, snapshot: str | None = None) -> Result[tuple[str, list[dict[str, Any]]], Refusal]:
        """Return `(resolved_snapshot, ordered_cards)` for all cards in snapshot."""
        ...

    def get_active_embedding_hashes(
        self, previous: str, current: str | None = None
    ) -> Result[tuple[str, str, set[str], list[tuple[str, str]]], Refusal]:
        """Return `(before_rev, after_rev, before_hashes, ordered_after_digest_record_pairs)`."""
        ...

    def get_active_claim_sections(
        self, snapshot: str | None, source_path: str
    ) -> Result[tuple[str, list[tuple[str, str, int, int, str]]], Refusal]:
        """Return `(resolved_snap, [(asserted_json, heading_json, start, end, blob_sha), ...])`."""
        ...

    def search(
        self,
        query: str,
        limit: int = 10,
        snapshot: str | None = None,
        include_historical: bool = False,
        subject: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        """Execute combined exact lookup + FTS5 BM25 search over cards and chunks."""
        ...

    def resolve_bundle_and_replace(
        self,
        validate_fn: Callable[[], Result[Any, Refusal]],
        stream_fn: Callable[[Any, Callable[[Iterable[str], Iterable[str], Iterable[str], Iterable[str]], Result[dict[str, Any], Refusal]]], Result[dict[str, Any], Refusal]],
    ) -> Result[dict[str, Any], Refusal]:
        """Optional combined hook helper when external callers validate and stream."""
        ...


class DagV2MemoryPort(Protocol):
    """Companion protocol for DAG v2 bidirectional edges, terms docs, locators, and gate receipts."""

    def upsert_dag_v2_snapshot(
        self,
        snapshot_revision: str,
        subject_systems: Iterable[dict[str, Any]],
        edges: Iterable[dict[str, Any]],
        terms_docs: Iterable[dict[str, Any]],
        locators: Iterable[dict[str, Any]],
        gate_receipts: Iterable[dict[str, Any]],
        storage_objects: Iterable[dict[str, Any]],
    ) -> Result[dict[str, Any], Refusal]:
        """Persist DAG v2 relational artifacts for `snapshot_revision`."""
        ...

    def get_edge(
        self, edge_id: str, snapshot: str | None = None
    ) -> Result[dict[str, Any] | None, Refusal]:
        """Fetch an EdgeTransitionV2 together with its attached EdgeTermsDoc entries."""
        ...

    def list_node_edges(
        self, node_id: str, snapshot: str | None = None, include_non_deductive: bool = True
    ) -> Result[dict[str, Any], Refusal]:
        """Return incoming and outgoing EdgeTransitionV2 records for `node_id`."""
        ...

    def get_artifact_locators(
        self, target_id: str, target_kind: str = "node", snapshot: str | None = None
    ) -> Result[list[dict[str, Any]], Refusal]:
        """Return stored ArtifactLocator records and health statuses for `target_id`."""
        ...

    def get_gate_receipt(
        self, target_id: str, target_kind: str = "node", snapshot: str | None = None
    ) -> Result[dict[str, Any] | None, Refusal]:
        """Return stored GateReceipt record for `(target_kind, target_id)`."""
        ...

    def list_subject_systems(self) -> Result[list[dict[str, Any]], Refusal]:
        """Return registered multi-domain subject taxonomy systems."""
        ...

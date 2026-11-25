"""Port protocols for PostgreSQL Research Memory synchronization and 384-d embeddings."""

from __future__ import annotations

from typing import Any, Protocol

from ..models import ExportSummary
from ..rop import Refusal, Result


class EmbeddingProviderPort(Protocol):
    """Protocol abstracting dense vector generation for Research Memory claims."""

    @property
    def model_name(self) -> str:
        """Identifier of the configured embedding model."""
        ...

    @property
    def dimensions(self) -> int:
        """Expected fixed embedding vector dimensionality."""
        ...

    def embed_texts(self, texts: list[str]) -> Result[list[list[float]], Refusal]:
        """Compute one fixed-dimension float vector per input string."""
        ...


class PostgresMemorySyncPort(Protocol):
    """Protocol abstracting atomic snapshot sync into PostgreSQL omega_memory.*."""

    def apply_schema(self) -> Result[None, Refusal]:
        """Apply idempotent DDL/RLS/HNSW definitions for omega_memory.*."""
        ...

    def fetch_cached_claim_embeddings(self, content_hashes: list[str]) -> Result[dict[str, list[float]], Refusal]:
        """Look up existing non-null embeddings keyed by content_sha256."""
        ...

    def sync_snapshot(
        self,
        summary: ExportSummary,
        cards: list[dict[str, Any]],
        content_hashes_by_claim_id: dict[str, str],
        embeddings_by_claim_id: dict[str, list[float]],
        chunks: list[dict[str, Any]] | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        """Atomically replace one snapshot in PostgreSQL and return measured counts/sizes."""
        ...

"""Pure domain ports for F6 External Ingestion CAS store and deterministic parsers.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Dict, Protocol, Tuple

from ..models.external_ingest import BlobStorageRecord, ParsedSourceDecomposition


class CasIngestStorePort(Protocol):
    """Port for SHA-256 CAS storage, triage registry deduplication, and ProposalV2 staging."""

    def store_blob(self, raw_bytes: bytes) -> Tuple[BlobStorageRecord, bool]: ...

    def lookup_triage(self, source_sha256: str) -> Dict[str, Any] | None: ...

    def record_triage(self, entry: Dict[str, Any]) -> None: ...

    def stage_proposal(self, proposal_v2: Dict[str, Any]) -> str: ...


class SourceParserPort(Protocol):
    """Port for deterministic offline decomposition of external source artifacts."""

    def parse(
        self,
        raw_bytes: bytes,
        *,
        filename: str = "",
        media_type: str = "",
        scheme_hint: str | None = None,
        identifier_hint: str | None = None,
        uri_hint: str | None = None,
    ) -> ParsedSourceDecomposition: ...


__all__ = ["CasIngestStorePort", "SourceParserPort"]

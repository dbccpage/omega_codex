"""Domain port protocol for Vector Store incremental sync and locator resolution."""

from __future__ import annotations

from typing import Any, Protocol, Sequence

from ..models import VectorStoreLocator
from ..rop import Refusal, Result


class VectorStoreSyncPort(Protocol):
    """Protocol abstracting incremental embedding_text_sha256 sync and VectorStoreLocator resolution."""

    def plan_sync_delta(
        self,
        known_hashes: set[str],
        candidates: Sequence[dict[str, Any]],
    ) -> Result[dict[str, Any], Refusal]:
        """Compute delta reusing known `embedding_text_sha256` entries and listing new/stale records."""
        ...

    def sync_batch(
        self,
        store_id: str,
        items: Sequence[dict[str, Any]],
        allow_remote: bool,
    ) -> Result[dict[str, Any], Refusal]:
        """Sync candidate records into `store_id`; must fail closed when `allow_remote` is False."""
        ...

    def resolve_locator(
        self,
        locator: VectorStoreLocator,
        allow_remote: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        """Resolve a VectorStoreLocator locally (cached/metadata) or remotely when `allow_remote` is True."""
        ...

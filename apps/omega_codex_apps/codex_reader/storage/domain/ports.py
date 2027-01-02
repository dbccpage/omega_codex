"""Pure domain ports for CAS storage, Redis cache/rate-limit, Global Config, Graph, and Vector Sync."""

from __future__ import annotations

from typing import Protocol, Sequence

from .models import (
    BlobAccessMode,
    BlobMetadata,
    BlobObject,
    FeatureFlag,
    GraphSubgraph,
    RateLimitResult,
    StorageError,
    VectorSyncPlan,
)
from .result import Result


class CasObjectStorePort(Protocol):
    def put_object(
        self,
        raw: bytes,
        content_type: str = "application/octet-stream",
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobMetadata, StorageError]: ...

    def get_object(
        self,
        storage_key: str,
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobObject, StorageError]: ...


class CacheAndRateLimitPort(Protocol):
    def get_cached(self, key: str) -> Result[str | None, StorageError]: ...

    def set_cached(self, key: str, value: str, ttl_seconds: int = 300) -> Result[None, StorageError]: ...

    def check_rate_limit(
        self, subject_key: str, limit: int = 60, window_seconds: int = 60
    ) -> Result[RateLimitResult, StorageError]: ...


class FeatureFlagsPort(Protocol):
    def get_flag(self, key: str, default: object = None) -> Result[FeatureFlag, StorageError]: ...

    def get_all_flags(self) -> Result[dict[str, object], StorageError]: ...


class GraphStorePort(Protocol):
    def query_chain(
        self, node_id: str, include_non_deductive: bool = False
    ) -> Result[GraphSubgraph, StorageError]: ...


class VectorSyncPort(Protocol):
    def plan_delta(
        self, known_hashes: set[str], items: Sequence[dict[str, object]]
    ) -> Result[VectorSyncPlan, StorageError]: ...

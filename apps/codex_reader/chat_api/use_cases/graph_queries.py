"""Pure use cases for DAG v2 graph overview, node/edge inspection, prerequisite chains, and gaps."""

from __future__ import annotations

from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    EdgeDetailV2,
    Err,
    GapsReport,
    GraphOverview,
    NodeDetailV2,
    PrerequisiteChainResult,
    Result,
)
from ..domain.v2_ports import DagV2ReadPort


class GetGraphOverviewUseCase:
    def __init__(self, read_port: DagV2ReadPort) -> None:
        self._read = read_port

    def execute(
        self,
        limit: int = 200,
        subject_filter: str | None = None,
        bucket_filter: str | None = None,
    ) -> Result[GraphOverview, ApiError]:
        if limit < 1 or limit > 5000:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "limit must be between 1 and 5000", 400))
        return self._read.get_overview(limit=limit, subject_filter=subject_filter, bucket_filter=bucket_filter)


class GetNodeDetailUseCase:
    def __init__(self, read_port: DagV2ReadPort) -> None:
        self._read = read_port

    def execute(self, node_id: str) -> Result[NodeDetailV2, ApiError]:
        cleaned = node_id.strip()
        if not cleaned:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "node_id is required", 400))
        return self._read.get_node(cleaned)


class GetEdgeDetailUseCase:
    def __init__(self, read_port: DagV2ReadPort) -> None:
        self._read = read_port

    def execute(self, edge_id: str) -> Result[EdgeDetailV2, ApiError]:
        cleaned = edge_id.strip()
        if not cleaned:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "edge_id is required", 400))
        return self._read.get_edge(cleaned)


class GetPrerequisiteChainUseCase:
    def __init__(self, read_port: DagV2ReadPort) -> None:
        self._read = read_port

    def execute(self, node_id: str, include_non_deductive: bool = False) -> Result[PrerequisiteChainResult, ApiError]:
        cleaned = node_id.strip()
        if not cleaned:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "node_id is required", 400))
        return self._read.get_prerequisite_chain(cleaned, include_non_deductive=include_non_deductive)


class GetGapsUseCase:
    def __init__(self, read_port: DagV2ReadPort) -> None:
        self._read = read_port

    def execute(
        self,
        kind: str | None = None,
        subject_filter: str | None = None,
        limit: int = 100,
    ) -> Result[GapsReport, ApiError]:
        if limit < 1 or limit > 2000:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "limit must be between 1 and 2000", 400))
        return self._read.get_gaps(kind=kind, subject_filter=subject_filter, limit=limit)

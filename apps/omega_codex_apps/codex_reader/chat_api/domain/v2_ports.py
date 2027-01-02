"""Pure domain ports for DAG v2 read queries, proposals, leases, rate limiting, and Rust gate verification."""

from __future__ import annotations

from typing import Protocol

from .v2_models import (
    ApiError,
    ContextPacketRequest,
    ContextPacketResult,
    EdgeDetailV2,
    GapsReport,
    GraphOverview,
    HybridSearchRequest,
    HybridSearchResult,
    IngestSourceRequest,
    LeaseClaimRequest,
    LeaseClaimResult,
    NodeDetailV2,
    PaperCompileRequest,
    PrerequisiteChainResult,
    ProposalRecord,
    Result,
)


class DagV2ReadPort(Protocol):
    def current_snapshot_seq(self) -> int: ...

    def current_snapshot_version(self) -> str: ...

    def get_overview(
        self,
        limit: int = 200,
        subject_filter: str | None = None,
        bucket_filter: str | None = None,
    ) -> Result[GraphOverview, ApiError]: ...

    def get_node(self, node_id: str) -> Result[NodeDetailV2, ApiError]: ...

    def get_edge(self, edge_id: str) -> Result[EdgeDetailV2, ApiError]: ...

    def get_prerequisite_chain(
        self, node_id: str, include_non_deductive: bool = False
    ) -> Result[PrerequisiteChainResult, ApiError]: ...

    def search_hybrid(self, req: HybridSearchRequest) -> Result[HybridSearchResult, ApiError]: ...

    def build_context_packet(self, req: ContextPacketRequest) -> Result[ContextPacketResult, ApiError]: ...

    def get_gaps(
        self,
        kind: str | None = None,
        subject_filter: str | None = None,
        limit: int = 100,
    ) -> Result[GapsReport, ApiError]: ...


class ProposalAndLeasePort(Protocol):
    def save_proposal(self, proposal: ProposalRecord) -> Result[ProposalRecord, ApiError]: ...

    def get_proposal(self, proposal_id: str) -> Result[ProposalRecord, ApiError]: ...

    def update_proposal_verification(
        self,
        proposal_id: str,
        gate_status: str,
        gate_receipt: dict[str, object],
    ) -> Result[ProposalRecord, ApiError]: ...

    def claim_lease(self, req: LeaseClaimRequest) -> Result[LeaseClaimResult, ApiError]: ...

    def validate_lease(
        self, claim_id: str, snapshot_revision: int, lease_token: str
    ) -> Result[bool, ApiError]: ...

    def check_lease_conflict(
        self,
        claim_id: str,
        snapshot_revision: int,
        actor_ref: str | None,
        lease_token: str | None,
    ) -> Result[bool, ApiError]: ...


class RustGateVerifierPort(Protocol):
    def verify_proposal(self, proposal_payload: dict[str, object]) -> Result[dict[str, object], ApiError]: ...


class RateLimiterPort(Protocol):
    def allow_request(self, actor_key: str) -> bool: ...


class PaperCompilerPort(Protocol):
    def compile_from_dag(self, req: PaperCompileRequest) -> Result[dict[str, object], ApiError]: ...


class ExternalIngestPort(Protocol):
    def ingest_source(self, req: IngestSourceRequest) -> Result[dict[str, object], ApiError]: ...

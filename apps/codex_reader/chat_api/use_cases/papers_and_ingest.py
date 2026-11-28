"""Pure use cases for Paper-from-DAG compilation (F5) and external source ingestion (F6)."""

from __future__ import annotations

from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    Err,
    IngestSourceRequest,
    Ok,
    PaperCompileRequest,
    ProposalRecord,
    Result,
)
from ..domain.v2_ports import (
    ExternalIngestPort,
    PaperCompilerPort,
    ProposalAndLeasePort,
)


class CompilePaperFromDagUseCase:
    def __init__(self, compiler: PaperCompilerPort) -> None:
        self._compiler = compiler

    def execute(self, req: PaperCompileRequest) -> Result[dict[str, object], ApiError]:
        clean_ids = tuple(str(i).strip() for i in req.dag_ids if str(i).strip())
        if not clean_ids:
            return Err(
                ApiError(
                    ApiErrorCode.VALIDATION_ERROR,
                    "dag_ids must be a non-empty list of DAG node IDs",
                    400,
                )
            )
        normalized = PaperCompileRequest(
            dag_ids=clean_ids,
            out_dir=req.out_dir,
            allow_conditional=req.allow_conditional,
            include_imagined=req.include_imagined,
            paper_id=req.paper_id,
            title=req.title,
        )
        return self._compiler.compile_from_dag(normalized)


class IngestExternalSourceUseCase:
    def __init__(
        self,
        ingest_port: ExternalIngestPort,
        proposal_repo: ProposalAndLeasePort,
    ) -> None:
        self._ingest = ingest_port
        self._repo = proposal_repo

    def execute(self, req: IngestSourceRequest) -> Result[dict[str, object], ApiError]:
        attach_to = (req.attach_to or "").strip() if req.attach_to is not None else ""
        if not attach_to and not req.allow_unplaced:
            return Err(
                ApiError(
                    ApiErrorCode.VALIDATION_ERROR,
                    "attach_to DAG node ID is required (or set allow_unplaced=True)",
                    400,
                )
            )
        res = self._ingest.ingest_source(req)
        if res.is_err():
            return res

        proposal_dict = res.value
        pid = str(proposal_dict.get("proposal_id", "")).strip()
        if pid:
            existing = self._repo.get_proposal(pid)
            if existing.is_err():
                new_nodes = list(proposal_dict.get("new_nodes") or [])
                new_edges = list(proposal_dict.get("new_edges") or [])
                terms_docs: list[object] = []
                for edge in new_edges:
                    if isinstance(edge, dict):
                        for d in edge.get("edge_terms_docs") or []:
                            if isinstance(d, dict):
                                terms_docs.append(d)
                raw_seq = proposal_dict.get("snapshot_seq")
                if type(raw_seq) is int:
                    snap_rev = raw_seq
                elif type(req.snapshot_revision) is int:
                    snap_rev = req.snapshot_revision
                else:
                    snap_rev = 1
                record = ProposalRecord(
                    proposal_id=pid,
                    snapshot_revision=snap_rev,
                    target_kind="subgraph",
                    actor_ref="agent:codex_papers_ingest",
                    gate_status=str(proposal_dict.get("triage_status") or "QUARANTINED_UNVERIFIED"),
                    payload={
                        "schema_version": "2.0.0",
                        "proposal_id": pid,
                        "snapshot_revision": snap_rev,
                        "actor_ref": "agent:codex_papers_ingest",
                        "target_kind": "subgraph",
                        "gate_status": "QUARANTINED_UNVERIFIED",
                        "nodes": new_nodes,
                        "edges": new_edges,
                        "terms_docs": terms_docs,
                    },
                    authority_effect="None",
                )
                self._repo.save_proposal(record)
        return Ok(proposal_dict)


__all__ = ["CompilePaperFromDagUseCase", "IngestExternalSourceUseCase"]

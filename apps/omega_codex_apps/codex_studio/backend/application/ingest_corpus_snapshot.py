"""Application use case orchestrating full corpus mapping and idempotent PG ingest."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import IngestReceipt
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.ports import (
    CorpusIngestRepositoryPort,
    CorpusSourcePort,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import Err, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.services import build_corpus_snapshot


@dataclass(frozen=True, slots=True)
class IngestCorpusSnapshotUseCase:
    """Read live DAG + atlas inputs, build deterministic 6NF snapshot, and ingest."""

    source_port: CorpusSourcePort
    repository_port: CorpusIngestRepositoryPort
    toolchain_sha256: str

    def run(self, recorded_at_iso: str) -> Result[IngestReceipt, Refusal]:
        """Execute full validation, transitive closure calculation, and SCD Type 2 ingest."""
        raw_res = self.source_port.load_raw_dag()
        if isinstance(raw_res, Err):
            return raw_res

        atlas_res = self.source_port.list_atlas_files()
        if isinstance(atlas_res, Err):
            return atlas_res

        snap_res = build_corpus_snapshot(
            raw_dag=raw_res.unwrap(),
            atlas_files=atlas_res.unwrap(),
            toolchain_sha256=self.toolchain_sha256,
        )
        if isinstance(snap_res, Err):
            return snap_res

        return self.repository_port.ingest_snapshot(snap_res.unwrap(), recorded_at_iso)

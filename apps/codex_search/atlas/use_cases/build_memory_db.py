"""Use case for atomic ingestion of a validated export bundle into Research Memory."""

from __future__ import annotations

from typing import Any

from apps.codex_search.atlas.domain.ports import ExportBundleReaderPort, ResearchMemoryStorePort, ValidatedExportBundle
from apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Refusal, Result


class BuildMemoryDbUseCase:
    """Validate export digests and atomically index a snapshot into ResearchMemoryStorePort."""

    def __init__(self, reader: ExportBundleReaderPort, store: ResearchMemoryStorePort) -> None:
        self._reader = reader
        self._store = store

    def execute(self, export_dir: Any) -> Result[dict[str, Any], Refusal]:
        bundle_res = self._reader.validate_bundle(export_dir)
        if bundle_res.is_err:
            return Err(bundle_res.unwrap_err())
        return self.execute_validated(bundle_res.unwrap())

    def execute_validated(self, bundle: ValidatedExportBundle) -> Result[dict[str, Any], Refusal]:
        summary = bundle.summary
        try:
            return self._store.replace_snapshot(
                summary,
                lambda: self._reader.stream_verified_lines(bundle.cards_path, summary.result_cards_jsonl_sha256.value),
                lambda: self._reader.stream_verified_lines(bundle.sections_path, summary.sections_jsonl_sha256.value),
                lambda: self._reader.stream_verified_lines(bundle.chunks_path, summary.chunks_jsonl_sha256.value),
                lambda: self._reader.stream_verified_lines(bundle.manifest_path, summary.manifest_jsonl_sha256.value),
            )
        except ValueError as exc:
            return Err(Refusal(AtlasErrorCode.EXPORT_DIGEST_MISMATCH, str(exc)))

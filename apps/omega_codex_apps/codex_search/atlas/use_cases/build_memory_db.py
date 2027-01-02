"""Use case for atomic ingestion of a validated export bundle into Research Memory."""

from __future__ import annotations

import json
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import EdgeTermsDoc, EdgeTransitionV2
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import (
    ExportBundleReaderPort,
    GraphStorePort,
    ResearchMemoryStorePort,
    ValidatedExportBundle,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Refusal, Result


def _load_jsonl_records(
    path: Any,
    reader: ExportBundleReaderPort | None = None,
    expected_sha: str | None = None,
) -> list[dict[str, Any]]:
    if path is None:
        return []
    rows: list[dict[str, Any]] = []
    if reader is not None and expected_sha is not None:
        with reader.stream_verified_lines(path, expected_sha) as lines:
            for raw in lines:
                line = raw.strip()
                if line:
                    rows.append(json.loads(line))
        return rows
    with open(path, "r", encoding="utf-8") as handle:
        for raw in handle:
            line = raw.strip()
            if line:
                rows.append(json.loads(line))
    return rows


class BuildMemoryDbUseCase:
    """Validate export digests and atomically index a snapshot into ResearchMemoryStorePort."""

    def __init__(
        self,
        reader: ExportBundleReaderPort,
        store: ResearchMemoryStorePort,
        graph_store: GraphStorePort | None = None,
    ) -> None:
        self._reader = reader
        self._store = store
        self._graph_store = graph_store

    def execute(self, export_dir: Any) -> Result[dict[str, Any], Refusal]:
        bundle_res = self._reader.validate_bundle(export_dir)
        if bundle_res.is_err:
            return Err(bundle_res.unwrap_err())
        return self.execute_validated(bundle_res.unwrap())

    def execute_validated(self, bundle: ValidatedExportBundle) -> Result[dict[str, Any], Refusal]:
        summary = bundle.summary
        try:
            res = self._store.replace_snapshot(
                summary,
                lambda: self._reader.stream_verified_lines(bundle.cards_path, summary.result_cards_jsonl_sha256.value),
                lambda: self._reader.stream_verified_lines(bundle.sections_path, summary.sections_jsonl_sha256.value),
                lambda: self._reader.stream_verified_lines(bundle.chunks_path, summary.chunks_jsonl_sha256.value),
                lambda: self._reader.stream_verified_lines(bundle.manifest_path, summary.manifest_jsonl_sha256.value),
            )
        except ValueError as exc:
            return Err(Refusal(AtlasErrorCode.EXPORT_DIGEST_MISMATCH, str(exc)))

        if res.is_err:
            return res

        v2_paths = getattr(bundle, "v2_paths", None) or {}
        if v2_paths and hasattr(self._store, "upsert_dag_v2_snapshot"):
            v2_digests = getattr(summary, "v2_sha256", None) or {}

            def _load_v2(kind: str) -> list[dict[str, Any]]:
                path = v2_paths.get(kind)
                if path is None:
                    return []
                digest_obj = v2_digests.get(kind)
                expected = digest_obj.value if digest_obj is not None else None
                return _load_jsonl_records(path, reader=self._reader, expected_sha=expected)

            try:
                subject_systems = _load_v2("subject_systems")
                edges = _load_v2("edge_transitions")
                terms_docs = _load_v2("edge_terms_docs")
                locators = _load_v2("artifact_locators")
                receipts = _load_v2("gate_receipts")
                storage_objs = _load_v2("storage_objects")
            except ValueError as exc:
                return Err(Refusal(AtlasErrorCode.EXPORT_DIGEST_MISMATCH, str(exc)))
            v2_res = self._store.upsert_dag_v2_snapshot(
                snapshot_revision=summary.snapshot_revision.value,
                subject_systems=subject_systems,
                edges=edges,
                terms_docs=terms_docs,
                locators=locators,
                gate_receipts=receipts,
                storage_objects=storage_objs,
            )
            if v2_res.is_err:
                return v2_res
            if self._graph_store is not None and edges:
                parsed_edges = []
                for e_row in edges:
                    er = EdgeTransitionV2.from_dict(e_row)
                    if er.is_ok:
                        parsed_edges.append(er.unwrap())
                parsed_docs = []
                for d_row in terms_docs:
                    dr = EdgeTermsDoc.from_dict(d_row)
                    if dr.is_ok:
                        parsed_docs.append(dr.unwrap())
                self._graph_store.upsert_subgraph(
                    snapshot_revision=summary.snapshot_revision.value,
                    nodes=[],
                    edges=parsed_edges,
                    terms_docs=parsed_docs,
                )
            payload = dict(res.unwrap())
            payload["dag_v2_indexed"] = v2_res.unwrap()
            from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import Ok
            return Ok(payload)

        return res

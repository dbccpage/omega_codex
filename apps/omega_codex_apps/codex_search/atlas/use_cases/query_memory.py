"""Use cases for querying Research Memory, work queues, embedding deltas, cards, and Git sources."""

from __future__ import annotations

import hashlib
import json
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import LineSpan, ResultCard
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import (
    GitRepositoryPort,
    ResearchMemoryStorePort,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    CARD_FIELDS,
    canonical_claim,
    card_fields,
    compute_term_cluster,
)


class GetResultUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self, identifier: str, snapshot: str | None = None, follow_discharge: bool = True
    ) -> Result[dict[str, Any], Refusal]:
        return self._store.get_result(identifier, snapshot=snapshot, follow_discharge=follow_discharge)


class GetDependenciesUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self,
        result_id: str,
        depth: int = 2,
        snapshot: str | None = None,
        include_non_deductive: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        res = self._store.get_dependencies(result_id, depth=depth, snapshot=snapshot)
        if res.is_err:
            return res
        payload = dict(res.unwrap())
        if hasattr(self._store, "list_node_edges"):
            edges_res = self._store.list_node_edges(
                payload["root_result_id"],
                snapshot=payload.get("snapshot_revision", snapshot),
                include_non_deductive=include_non_deductive,
            )
            if edges_res.is_ok:
                payload["v2_edges"] = edges_res.unwrap()
        return Ok(payload)


class GetEdgeUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(self, edge_id: str, snapshot: str | None = None) -> Result[dict[str, Any], Refusal]:
        if not hasattr(self._store, "get_edge"):
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, "Store does not support DAG v2 edge queries"))
        res = self._store.get_edge(edge_id, snapshot=snapshot)
        if res.is_err:
            return Err(res.unwrap_err())
        edge = res.unwrap()
        if edge is None:
            return Err(Refusal(AtlasErrorCode.UNKNOWN_RESULT, f"Unknown edge: {edge_id}"))
        return Ok(edge)


class VerifyLocatorsUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self,
        target_id: str,
        target_kind: str = "node",
        snapshot: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        if not hasattr(self._store, "get_artifact_locators"):
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, "Store does not support ArtifactLocator queries"))
        res = self._store.get_artifact_locators(target_id, target_kind=target_kind, snapshot=snapshot)
        if res.is_err:
            return Err(res.unwrap_err())
        locators = res.unwrap()
        receipt = None
        if hasattr(self._store, "get_gate_receipt"):
            rec_res = self._store.get_gate_receipt(target_id, target_kind=target_kind, snapshot=snapshot)
            if rec_res.is_ok:
                receipt = rec_res.unwrap()
        return Ok(
            {
                "target_id": target_id,
                "target_kind": target_kind,
                "locators": locators,
                "gate_receipt": receipt,
            }
        )


class GetTermClusterUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self, result_id: str, depth: int, snapshot: str | None, terms: list[str]
    ) -> Result[dict[str, Any], Refusal]:
        if depth not in (1, 2):
            return Err(Refusal(AtlasErrorCode.INVALID_DEPTH, "Choose a term-cluster depth of 1 or 2"))
        cone_res = self._store.get_dependencies(result_id, depth=depth, snapshot=snapshot)
        if cone_res.is_err:
            return Err(cone_res.unwrap_err())
        cone = cone_res.unwrap()
        root_id = cone["root_result_id"]
        if root_id not in cone["nodes"]:
            return Err(Refusal(AtlasErrorCode.UNKNOWN_RESULT, f"Unknown result: {result_id}"))
        card_res = self._store.get_result(root_id, snapshot=cone["snapshot_revision"], follow_discharge=False)
        if card_res.is_err:
            return Err(card_res.unwrap_err())
        card_payload = card_res.unwrap()
        if not card_payload.get("found"):
            return Err(Refusal(AtlasErrorCode.UNKNOWN_RESULT, f"Unknown result: {result_id}"))
        return compute_term_cluster(cone, card_payload["result_card"], result_id, depth, terms)


class WorkQueueUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self,
        snapshot: str | None,
        queue: str | None,
        limit: int,
        subject: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        if limit < 0:
            return Err(Refusal(AtlasErrorCode.INVALID_LIMIT, "Queue limit must be nonnegative"))
        cards_res = self._store.iter_result_cards(snapshot)
        if cards_res.is_err:
            return Err(cards_res.unwrap_err())
        snap, cards = cards_res.unwrap()
        queues: dict[str, dict[str, Any]] = {name: {"count": 0, "items": []} for name in ("Q1", "Q2", "Q3", "Q4")}
        unqueued = 0
        for card_dict in cards:
            card_obj = ResultCard.from_dict(card_dict)
            if not card_obj.matches_subject(subject):
                continue
            assignment = card_obj.classify_work_queue()
            if assignment is None:
                unqueued += 1
                continue
            name, reason = assignment.as_tuple()
            entry = queues[name]
            entry["count"] += 1
            if (queue is None or name == queue) and len(entry["items"]) < limit:
                item: dict[str, Any] = {"result_id": card_dict["result_id"], "reason": reason}
                if card_dict.get("primary_subject_code"):
                    item["primary_subject_code"] = card_dict["primary_subject_code"]
                if card_dict.get("descriptive_slug"):
                    item["descriptive_slug"] = card_dict["descriptive_slug"]
                entry["items"].append(item)
        out: dict[str, Any] = {
            "snapshot_revision": snap,
            "unqueued": unqueued,
            "queues": queues if queue is None else {queue: queues[queue]},
        }
        if subject is not None:
            out["subject_filter"] = subject
        return Ok(out)


class EmbeddingDeltaUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self, previous: str, current: str | None, limit: int
    ) -> Result[dict[str, Any], Refusal]:
        if limit < 0:
            return Err(Refusal(AtlasErrorCode.INVALID_LIMIT, "Embedding delta limit must be nonnegative"))
        res = self._store.get_active_embedding_hashes(previous, current)
        if res.is_err:
            return Err(res.unwrap_err())
        before, after, known, after_pairs = res.unwrap()
        total = new_count = 0
        items: list[dict[str, str]] = []
        for digest, record_id in after_pairs:
            total += 1
            if digest not in known:
                new_count += 1
                if len(items) < limit:
                    items.append({"embedding_text_sha256": digest, "record_id": record_id})
        reused = total - new_count
        return Ok(
            {
                "previous_revision": before,
                "snapshot_revision": after,
                "active_unique_texts": total,
                "reused": reused,
                "new": new_count,
                "removed": len(known) - reused,
                "omitted_new": new_count - len(items),
                "items": items,
            }
        )


class FetchSourceUseCase:
    def __init__(self, git: GitRepositoryPort) -> None:
        self._git = git

    def execute(
        self,
        path: str,
        revision: str = "HEAD",
        start_line: int | None = None,
        end_line: int | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        rev_res = self._git.resolve_commit(revision)
        if rev_res.is_err:
            return Err(rev_res.unwrap_err())
        commit_sha = rev_res.unwrap()
        blob_res = self._git.read_blob(commit_sha, path)
        if blob_res.is_err:
            return Err(blob_res.unwrap_err())
        raw = blob_res.unwrap()
        blob_sha256 = hashlib.sha256(raw).hexdigest()
        lines = raw.decode("utf-8", errors="replace").splitlines()
        s = 1 if start_line is None else start_line
        e = len(lines) if end_line is None else end_line
        if start_line is not None or end_line is not None:
            span_res = LineSpan.create(s, e, total_lines=len(lines), path=path)
            if span_res.is_err:
                return Err(span_res.unwrap_err())
        excerpt = "\n".join(lines[s - 1 : e])
        return Ok(
            {
                "snapshot_revision": commit_sha,
                "path": path,
                "source_blob_sha256": blob_sha256,
                "line_span": [s, e],
                "total_lines": len(lines),
                "text": excerpt,
            }
        )


class CheckCardUseCase:
    def __init__(self, store: ResearchMemoryStorePort, git: GitRepositoryPort) -> None:
        self._store = store
        self._fetch = FetchSourceUseCase(git)

    def execute(self, result_id: str, path: str, snapshot: str | None) -> Result[dict[str, Any], Refusal]:
        rid = result_id.upper()
        sec_res = self._store.get_active_claim_sections(snapshot, path)
        if sec_res.is_err:
            return Err(sec_res.unwrap_err())
        snap, rows = sec_res.unwrap()
        matches = [
            (start, end, digest)
            for claims_json, heading_json, start, end, digest in rows
            if json.loads(claims_json) == [rid] and canonical_claim(json.loads(heading_json)) == rid
        ]
        if len(matches) != 1:
            return Err(
                Refusal(
                    AtlasErrorCode.CARD_SECTION_MISMATCH,
                    f"Expected one active claim section for {rid} in {path}, found {len(matches)}",
                )
            )
        start, end, digest = matches[0]
        src_res = self._fetch.execute(path, revision=snap, start_line=start, end_line=end)
        if src_res.is_err:
            return Err(src_res.unwrap_err())
        source = src_res.unwrap()
        if source["source_blob_sha256"] != digest:
            return Err(Refusal(AtlasErrorCode.SOURCE_DIGEST_MISMATCH, f"Indexed source digest differs for {path}"))
        fields = card_fields({"body": source["text"]})
        if tuple(fields) != CARD_FIELDS:
            return Err(
                Refusal(
                    AtlasErrorCode.CARD_FIELD_ORDER_MISMATCH,
                    f"Expected five leading fields in order for {rid}, found {fields}",
                )
            )
        return Ok(
            {
                "result_id": rid,
                "snapshot_revision": snap,
                "source_path": path,
                "line_span": [start, end],
                "source_blob_sha256": digest,
                "fields": fields,
            }
        )


class SearchMemoryUseCase:
    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self,
        query: str,
        limit: int = 10,
        snapshot: str | None = None,
        include_historical: bool = False,
        subject: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        return self._store.search(
            query,
            limit=limit,
            snapshot=snapshot,
            include_historical=include_historical,
            subject=subject,
        )

"""Published, snapshot-pinned DAG reads without loading document blob collections.

New snapshots retain canonical cards and bounded source sections. Older snapshots
can reconstruct card metadata from the existing relations; missing prose headings
are never invented from claim identifiers.
"""

# ruff: noqa: BLE001 -- public storage boundaries return typed Refusals for driver/decoding failures

from __future__ import annotations

import json
import math
import re
from collections.abc import Sequence
from copy import deepcopy
from itertools import pairwise
from typing import Any

from ..domain.models import ResultCard
from ..domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result

_MAX_PARENT_CHUNKS = 16
_MAX_PARENT_BYTES = 32 * 1024
_ID = re.compile(r"^(DER|OWE|TFQ|IMG|SYS|MED|THE|ENG)[-_](\d{1,5})$", re.IGNORECASE)


def _object(value: Any) -> dict[str, Any]:
    if isinstance(value, str):
        value = json.loads(value)
    if not isinstance(value, dict):
        raise TypeError("Expected a PostgreSQL JSON object")
    return deepcopy(value)


def _identifier(value: str) -> str:
    value = value.strip()
    match = _ID.fullmatch(value)
    return f"{match[1].upper()}-{match[2]}" if match else value


class PostgresDagQueries:
    """Read side of ResearchMemoryStorePort; the concrete store supplies connections."""

    def _connect(self) -> Any:
        raise NotImplementedError

    def resolve_snapshot(self, requested: str | None = None) -> Result[str, Refusal]:
        raise NotImplementedError

    def _published_dag_snapshot(self, conn: Any, requested: str | None) -> Result[str, Refusal]:
        resolved = self.resolve_snapshot(requested)
        if resolved.is_err:
            return Err(resolved.unwrap_err())
        snapshot = resolved.unwrap()
        row = conn.execute(
            "SELECT snapshot_revision FROM omega_memory.snapshots "
            "WHERE snapshot_revision = %s AND is_published = TRUE",
            (snapshot,),
        ).fetchone()
        if row is None:
            return Err(Refusal(AtlasErrorCode.UNKNOWN_SNAPSHOT, f"Snapshot is not published: {snapshot}"))
        return Ok(snapshot)

    @staticmethod
    def _has_claim_sections(conn: Any) -> bool:
        row = conn.execute("SELECT to_regclass('omega_memory.claim_sections')").fetchone()
        return row is not None and row[0] is not None

    def _dag_cards_on_conn(
        self, conn: Any, snapshot: str, identifiers: list[str] | None = None
    ) -> dict[str, dict[str, Any]]:
        where = " AND cv.claim_id = ANY(%s)" if identifiers is not None else ""
        params = (snapshot, identifiers) if identifiers is not None else (snapshot,)
        rows = conn.execute(
            "SELECT to_jsonb(cv) - 'embedding' - 'fts_doc' FROM omega_memory.claim_versions cv "
            f"WHERE cv.claim_version = %s{where} ORDER BY cv.claim_id",
            params,
        ).fetchall()
        cards: dict[str, dict[str, Any]] = {}
        legacy: dict[str, dict[str, Any]] = {}
        for (raw,) in rows:
            stored = _object(raw)
            rid = stored["claim_id"]
            canonical = stored.get("card_json")
            if canonical is not None:
                card = _object(canonical)
                if card.get("result_id") != rid or card.get("claim_version", snapshot) != snapshot:
                    raise ValueError(f"Canonical card identity differs for {rid}")
                if card.get("snapshot_revision", snapshot) != snapshot:
                    raise ValueError(f"Canonical card snapshot differs for {rid}")
                if card.get("statement") != stored.get("statement"):
                    raise ValueError(f"Canonical and indexed statements differ for {rid}")
                for key in (
                    "code", "title", "bucket", "status_detail", "effective_status", "holds_on", "defines_terms",
                    "discharged_by", "verification_types", "human_reviewed", "human_review_record", "evidence_state",
                    "lean_module", "lean_file", "lean_receipt", "lean_theorems", "rust_checks", "receipt_binding_scope",
                    "subject_taxonomy", "primary_subject_key", "primary_subject_code", "claim_role", "descriptive_slug",
                ):
                    if key in card and key in stored and card[key] != stored[key]:
                        raise ValueError(f"Canonical and indexed {key} differ for {rid}")
                cards[rid] = card
                continue
            context = stored.get("packet_context") or {}
            card = _object(context) if context else {}
            card.update({
                "result_id": rid,
                "claim_version": snapshot,
                "snapshot_revision": snapshot,
                **{key: stored.get(key) for key in (
                    "code", "title", "layer", "bucket", "status_detail", "effective_status", "statement",
                    "lean_module", "lean_file", "lean_receipt", "human_reviewed", "human_review_record",
                    "tripartite_classification", "subject_taxonomy", "primary_subject_key", "primary_subject_code",
                    "claim_role", "descriptive_slug", "content_sha256", "statement_sha256", "node_revision", "gate_status",
                )},
                **{key: list(stored.get(key) or ()) for key in (
                    "verification_types", "holds_on", "defines_terms", "discharged_by", "lean_theorems",
                    "rust_checks", "doc_refs", "outgoing_edge_ids", "incoming_edge_ids",
                )},
                "evidence_state": stored.get("evidence_state") or {},
                "receipt_binding_scope": stored.get("receipt_binding_scope") or "NONE",
                "counterexamples_and_excluded_scope": list(stored.get("counterexamples") or ()),
            })
            card["verification_mode"] = card.get("verification_mode") or card["evidence_state"].get("gated_execution_summary", "NONE")
            for key in ("rust_modules", "negative_witnesses", "source_spans", "incoming_dependencies", "outgoing_dependencies", "inference_steps", "motivation_links"):
                card.setdefault(key, [])
            card.setdefault("holds_on_definitions", {})
            cards[rid] = card
            legacy[rid] = card
        if legacy:
            self._hydrate_legacy_dag_cards(conn, snapshot, legacy)
        return cards

    @staticmethod
    def _hydrate_legacy_dag_cards(conn: Any, snapshot: str, cards: dict[str, dict[str, Any]]) -> None:
        ids = list(cards)
        steps: dict[str, dict[str, Any]] = {}
        for (raw,) in conn.execute(
            "SELECT to_jsonb(s) FROM omega_memory.inference_steps s "
            "WHERE s.conclusion_version = %s AND s.conclusion_claim_id = ANY(%s) ORDER BY s.step_id",
            (snapshot, ids),
        ).fetchall():
            row = _object(raw)
            step = {
                "step_id": row["step_id"], "conclusion_id": row["conclusion_claim_id"],
                "conclusion_version": row["conclusion_version"], "method": row["method"],
                "grouping_origin": row["grouping_origin"], "applicable_terms": row.get("applicable_terms") or [],
                "verification_type": row["verification_type"], "evidence_receipt": row.get("evidence_receipt_path"),
                "jointly_required_premises": [],
            }
            if cards[row["conclusion_claim_id"]]["inference_steps"]:
                continue
            steps[row["step_id"]] = step
        if steps:
            for (raw,) in conn.execute(
                "SELECT to_jsonb(p) FROM omega_memory.step_premises p "
                "WHERE p.conclusion_version = %s AND p.step_id = ANY(%s) "
                "ORDER BY p.step_id, p.premise_claim_id, p.edge_kind",
                (snapshot, list(steps)),
            ).fetchall():
                row = _object(raw)
                step = steps[row["step_id"]]
                step["jointly_required_premises"].append({
                    "premise_id": row["premise_claim_id"], "premise_version": row["premise_version"],
                    "edge_kind": row["edge_kind"], "is_jointly_required": row["is_jointly_required"],
                    "note": row.get("premise_note") or "",
                })
        for step in steps.values():
            cards[step["conclusion_id"]]["inference_steps"].append(step)
        for card in cards.values():
            if not card["incoming_dependencies"]:
                for step in card["inference_steps"]:
                    for premise in step["jointly_required_premises"]:
                        edge = {"from": premise["premise_id"], "kind": premise["edge_kind"], "note": premise["note"]}
                        if edge not in card["incoming_dependencies"]:
                            card["incoming_dependencies"].append(edge)
        for (raw,) in conn.execute(
            "SELECT to_jsonb(m) FROM omega_memory.motivation_links m "
            "WHERE m.to_version = %s AND m.to_claim_id = ANY(%s) "
            "ORDER BY m.to_claim_id, m.from_claim_id, m.link_kind",
            (snapshot, ids),
        ).fetchall():
            row = _object(raw)
            card = cards[row["to_claim_id"]]
            link = {
                "from_id": row["from_claim_id"], "from_version": row["from_version"],
                "to_id": row["to_claim_id"], "to_version": row["to_version"],
                "kind": row["link_kind"], "note": row.get("note") or "",
            }
            if link not in card["motivation_links"]:
                card["motivation_links"].append(link)
            edge = {"from": row["from_claim_id"], "kind": row["link_kind"], "note": row.get("note") or ""}
            if edge not in card["incoming_dependencies"]:
                card["incoming_dependencies"].append(edge)
        for (raw,) in conn.execute(
            "SELECT to_jsonb(e) FROM omega_memory.evidence_links e "
            "WHERE e.claim_version = %s AND e.claim_id = ANY(%s) "
            "AND e.evidence_id LIKE '%%:source_span:%%' ORDER BY e.evidence_id",
            (snapshot, ids),
        ).fetchall():
            row = _object(raw)
            card = cards[row["claim_id"]]
            span = {"kind": row["evidence_role"], "source_path": row["source_path"],
                    "source_blob_sha256": row["source_blob_sha256"],
                    "line_span": [row["line_start"], row["line_end"]]}
            if span not in card["source_spans"]:
                card["source_spans"].append(span)
        for rid, to_id, kind, note in conn.execute(
            "SELECT p.premise_claim_id, s.conclusion_claim_id, p.edge_kind, p.premise_note "
            "FROM omega_memory.step_premises p JOIN omega_memory.inference_steps s "
            "ON s.step_id = p.step_id AND s.conclusion_version = p.conclusion_version "
            "WHERE p.premise_version = %s AND p.premise_claim_id = ANY(%s) "
            "ORDER BY p.premise_claim_id, s.conclusion_claim_id, p.edge_kind",
            (snapshot, ids),
        ).fetchall():
            edge = {"to": to_id, "kind": kind, "note": note or ""}
            if edge not in cards[rid]["outgoing_dependencies"]:
                cards[rid]["outgoing_dependencies"].append(edge)
        for rid, to_id, kind, note in conn.execute(
            "SELECT m.from_claim_id, m.to_claim_id, m.link_kind, m.note FROM omega_memory.motivation_links m "
            "WHERE m.from_version = %s AND m.from_claim_id = ANY(%s) "
            "ORDER BY m.from_claim_id, m.to_claim_id, m.link_kind",
            (snapshot, ids),
        ).fetchall():
            edge = {"to": to_id, "kind": kind, "note": note or ""}
            if edge not in cards[rid]["outgoing_dependencies"]:
                cards[rid]["outgoing_dependencies"].append(edge)
        terms = sorted({term for card in cards.values() for term in card["holds_on"]})
        if terms:
            suppliers: dict[str, list[dict[str, Any]]] = {term: [] for term in terms}
            for term, rid, title, status, statement in conn.execute(
                "SELECT term, cv.claim_id, cv.title, cv.status_detail, cv.statement "
                "FROM omega_memory.claim_versions cv CROSS JOIN LATERAL unnest(cv.defines_terms) term "
                "WHERE cv.claim_version = %s AND term = ANY(%s) ORDER BY term, cv.claim_id",
                (snapshot, terms),
            ).fetchall():
                suppliers[term].append({"supplier_id": rid, "title": title, "status_detail": status, "statement": statement})
            for card in cards.values():
                if not card["holds_on_definitions"]:
                    card["holds_on_definitions"] = {term: suppliers[term] for term in card["holds_on"]}

    def _dag_lookup_on_conn(self, conn: Any, snapshot: str, identifier: str) -> tuple[list[str], str]:
        value = _identifier(identifier)
        rows = conn.execute(
            "SELECT cv.claim_id, CASE "
            "WHEN upper(cv.claim_id) = upper(%s) THEN 0 WHEN upper(cv.code) = upper(%s) THEN 1 "
            "WHEN %s = ANY(cv.lean_theorems) THEN 2 ELSE 3 END AS priority "
            "FROM omega_memory.claim_versions cv WHERE cv.claim_version = %s AND ("
            "upper(cv.claim_id) = upper(%s) OR upper(cv.code) = upper(%s) OR %s = ANY(cv.lean_theorems) "
            "OR (cv.descriptive_slug <> '' AND lower(cv.descriptive_slug) = lower(%s))) "
            "ORDER BY priority, CASE WHEN cv.bucket = 'DERIVED' THEN 0 ELSE 1 END, cv.claim_id",
            (value, value, value, snapshot, value, value, value, value),
        ).fetchall()
        if not rows:
            return [], ""
        priority = rows[0][1]
        ids = [row[0] for row in rows if row[1] == priority]
        via = ("result_id", "code", "lean_theorem", "descriptive_slug")[priority]
        if priority >= 2:
            via += f" ({identifier} -> {', '.join(ids)})"
        return ids, via

    def get_result(self, identifier: str, snapshot: str | None = None, follow_discharge: bool = True) -> Result[dict[str, Any], Refusal]:
        try:
            with self._connect() as conn:
                resolved = self._published_dag_snapshot(conn, snapshot)
                if resolved.is_err:
                    return Err(resolved.unwrap_err())
                snap = resolved.unwrap()
                ids, via = self._dag_lookup_on_conn(conn, snap, identifier)
                if not ids:
                    return Ok({"found": False, "query": identifier, "snapshot_revision": snap})
                card = self._dag_cards_on_conn(conn, snap, ids[:1])[ids[0]]
                discharged = self._dag_cards_on_conn(conn, snap, card["discharged_by"]) if follow_discharge and card["discharged_by"] else {}
                return Ok({"found": True, "matched_via": via, "snapshot_revision": snap,
                           "result_card": card, "discharging_results": [discharged[rid] for rid in card["discharged_by"] if rid in discharged]})
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG get_result failed: {exc}"))

    def get_card_by_id(self, snapshot: str, result_id: str) -> Result[dict[str, Any] | None, Refusal]:
        try:
            with self._connect() as conn:
                resolved = self._published_dag_snapshot(conn, snapshot)
                if resolved.is_err:
                    return Err(resolved.unwrap_err())
                rid = _identifier(result_id)
                return Ok(self._dag_cards_on_conn(conn, resolved.unwrap(), [rid]).get(rid))
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG card lookup failed: {exc}"))

    def iter_result_cards(self, snapshot: str | None = None) -> Result[tuple[str, list[dict[str, Any]]], Refusal]:
        try:
            with self._connect() as conn:
                resolved = self._published_dag_snapshot(conn, snapshot)
                if resolved.is_err:
                    return Err(resolved.unwrap_err())
                snap = resolved.unwrap()
                return Ok((snap, list(self._dag_cards_on_conn(conn, snap).values())))
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG catalog read failed: {exc}"))

    def get_dependencies(self, result_id: str, depth: int = 2, snapshot: str | None = None) -> Result[dict[str, Any], Refusal]:
        if type(depth) is not int or depth < 0:
            return Err(Refusal(AtlasErrorCode.INVALID_DEPTH, "Dependency depth must be a non-negative integer"))
        try:
            with self._connect() as conn:
                resolved = self._published_dag_snapshot(conn, snapshot)
                if resolved.is_err:
                    return Err(resolved.unwrap_err())
                snap = resolved.unwrap()
                ids, _ = self._dag_lookup_on_conn(conn, snap, result_id)
                root = ids[0] if ids else _identifier(result_id)
                visited, frontier = {root}, [root]
                nodes: dict[str, Any] = {}
                edges: list[dict[str, Any]] = []
                steps: dict[str, dict[str, Any]] = {}
                for level in range(depth + 1):
                    if not frontier:
                        break
                    cards = self._dag_cards_on_conn(conn, snap, frontier)
                    next_frontier = []
                    for rid, card in cards.items():
                        nodes[rid] = {key: card.get(key) for key in (
                            "result_id", "title", "bucket", "status_detail", "effective_status", "holds_on",
                            "discharged_by", "primary_subject_code", "descriptive_slug",
                        )}
                        if level == depth:
                            continue
                        for step in card.get("inference_steps", []):
                            steps[step["step_id"]] = step
                        incoming = [{"from": did, "kind": "discharges", "note": ""} for did in card["discharged_by"]]
                        incoming.extend(card.get("incoming_dependencies", []))
                        for inc in incoming:
                            edge = {"from": inc["from"], "to": rid, "kind": inc["kind"], "note": inc.get("note", "")}
                            if edge not in edges:
                                edges.append(edge)
                            if inc["from"] not in visited:
                                visited.add(inc["from"])
                                next_frontier.append(inc["from"])
                    frontier = next_frontier
                return Ok({"root_result_id": root, "snapshot_revision": snap, "depth": depth,
                           "nodes": nodes, "edges": edges, "inference_steps": list(steps.values())})
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG dependency read failed: {exc}"))

    def get_section_by_id(self, snapshot: str, section_id: str) -> Result[dict[str, Any] | None, Refusal]:
        try:
            with self._connect() as conn:
                resolved = self._published_dag_snapshot(conn, snapshot)
                if resolved.is_err:
                    return Err(resolved.unwrap_err())
                snap = resolved.unwrap()
                if self._has_claim_sections(conn):
                    row = conn.execute(
                        "SELECT CASE WHEN octet_length(section_json::text) <= %s THEN section_json ELSE NULL END "
                        "FROM omega_memory.claim_sections WHERE snapshot_revision = %s AND section_id = %s",
                        (_MAX_PARENT_BYTES, snap, section_id),
                    ).fetchone()
                    if row:
                        if row[0] is None:
                            return Ok(None)
                        section = _object(row[0])
                        if section.get("section_id") != section_id or section.get("snapshot_revision") != snap:
                            raise ValueError("Stored section identity differs from its snapshot key")
                        if len(json.dumps(section, ensure_ascii=False).encode()) <= _MAX_PARENT_BYTES:
                            return Ok(section)
                        return Ok(None)
                rows = conn.execute(
                    "SELECT CASE WHEN octet_length(rc.text) + octet_length(rc.raw_body) <= %s "
                    "THEN to_jsonb(rc) - 'embedding' - 'fts_doc' ELSE NULL END "
                    "FROM omega_memory.retrieval_chunks rc WHERE rc.snapshot_revision = %s AND rc.parent_section_id = %s "
                    "ORDER BY rc.chunk_ordinal LIMIT %s",
                    (_MAX_PARENT_BYTES, snap, section_id, _MAX_PARENT_CHUNKS + 1),
                ).fetchall()
                if any(row[0] is None for row in rows):
                    return Ok(None)
                chunks = [_object(row[0]) for row in rows]
                if not chunks or len(chunks) > _MAX_PARENT_CHUNKS:
                    return Ok(None)
                first = chunks[0]
                if first["total_chunks_in_section"] != len(chunks) or [c["chunk_ordinal"] for c in chunks] != list(range(1, len(chunks) + 1)):
                    return Ok(None)
                provenance = ("source_path", "source_blob_sha256", "edition", "section_status", "asserted_claims", "holds_on")
                if any(any(chunk.get(key) != first.get(key) for key in provenance) for chunk in chunks):
                    return Ok(None)
                if len(chunks) == 1:
                    text = first["text"]
                else:
                    bodies = [chunk.get("raw_body") for chunk in chunks]
                    if any(not isinstance(body, str) or not body for body in bodies):
                        return Ok(None)
                    header = first["text"].removesuffix(bodies[0])
                    if any(chunk["text"] != header + body for chunk, body in zip(chunks, bodies)):
                        return Ok(None)
                    if any(right["line_start"] != left["line_end"] + 1 for left, right in pairwise(chunks)):
                        return Ok(None)
                    text = header + "\n".join(bodies)
                if len(text.encode()) > _MAX_PARENT_BYTES:
                    return Ok(None)
                return Ok({"section_id": section_id, "snapshot_revision": snap,
                           **{key: first.get(key) for key in provenance}, "text": text,
                           "line_span": [min(c["line_start"] for c in chunks), max(c["line_end"] for c in chunks)],
                           "projection_scope": "complete_bounded_chunks_without_heading_metadata"})
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG section read failed: {exc}"))

    def get_active_claim_sections(self, snapshot: str | None, source_path: str) -> Result[tuple[str, list[tuple[str, str, int, int, str]]], Refusal]:
        try:
            with self._connect() as conn:
                resolved = self._published_dag_snapshot(conn, snapshot)
                if resolved.is_err:
                    return Err(resolved.unwrap_err())
                snap = resolved.unwrap()
                rows = []
                if self._has_claim_sections(conn):
                    rows = conn.execute(
                        "SELECT section_json - 'text' - 'raw_body' FROM omega_memory.claim_sections WHERE snapshot_revision = %s AND source_path = %s "
                        "AND section_json->>'edition' = 'active_codex' AND section_json->>'role' = 'derivation_text' "
                        "ORDER BY (section_json->'line_span'->>0)::integer, section_id",
                        (snap, source_path),
                    ).fetchall()
                sections = [_object(row[0]) for row in rows]
                if any(section.get("snapshot_revision") != snap or section.get("source_path") != source_path for section in sections):
                    raise ValueError("Stored claim-section provenance differs from its indexed key")
                if not sections:
                    legacy = conn.execute(
                        "SELECT 1 FROM omega_memory.retrieval_chunks WHERE snapshot_revision = %s AND source_path = %s "
                        "AND edition = 'active_codex' AND role = 'derivation_text' LIMIT 1",
                        (snap, source_path),
                    ).fetchone()
                    if legacy:
                        return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, "This snapshot retains chunks but not source claim-section headings; fetch the pinned Git source"))
                return Ok((snap, [(json.dumps(s["asserted_claims"]), json.dumps(s["heading_path"]),
                                   s["line_span"][0], s["line_span"][1], s["source_blob_sha256"]) for s in sections]))
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG active-section read failed: {exc}"))

    def get_active_embedding_hashes(self, previous: str, current: str | None = None) -> Result[tuple[str, str, set[str], list[tuple[str, str]]], Refusal]:
        try:
            with self._connect() as conn:
                before = self._published_dag_snapshot(conn, previous)
                after = self._published_dag_snapshot(conn, current)
                if before.is_err or after.is_err:
                    return Err(before.unwrap_err() if before.is_err else after.unwrap_err())
                has_sections = self._has_claim_sections(conn)

                def hashes(snapshot: str) -> list[tuple[str, str]]:
                    section_sql = (
                        " UNION ALL SELECT section_json->>'embedding_text_sha256', section_id "
                        "FROM omega_memory.claim_sections WHERE snapshot_revision = %s "
                        "AND section_json->>'edition' = 'active_codex' AND section_json->>'role' <> 'generated_index'"
                    ) if has_sections else ""
                    params = (snapshot, snapshot) if has_sections else (snapshot,)
                    return [(str(digest), str(record)) for digest, record in conn.execute(
                        "SELECT digest, min(record_id) FROM (SELECT embedding_text_sha256 AS digest, chunk_id AS record_id "
                        "FROM omega_memory.retrieval_chunks WHERE snapshot_revision = %s AND edition = 'active_codex' "
                        "AND role <> 'generated_index'" + section_sql + ") records "
                        "WHERE digest IS NOT NULL AND digest <> '' GROUP BY digest ORDER BY digest", params,
                    ).fetchall()]

                old, new = before.unwrap(), after.unwrap()
                return Ok((old, new, {digest for digest, _ in hashes(old)}, hashes(new)))
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG embedding-delta read failed: {exc}"))

    def _search_rows(self, query: str, **kwargs: Any) -> Result[dict[str, Any], Refusal]:
        raise NotImplementedError

    def search(
        self, query: str, limit: int = 10, snapshot: str | None = None,
        include_historical: bool = False, subject: str | None = None,
        query_embedding: Sequence[float] | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        """Hydrate ranked PostgreSQL hits to the complete packet card contract.

        The old ``bm25_score`` key is a compatibility alias for RRF, explicitly
        labelled on each hit. It is not a newly computed BM25 score.
        """
        if type(limit) is not int or limit < 0:
            return Err(Refusal(AtlasErrorCode.INVALID_LIMIT, "Search limit must be a non-negative integer"))
        if query_embedding is not None:
            if isinstance(query_embedding, (str, bytes, bytearray)) or not isinstance(query_embedding, Sequence) or len(query_embedding) != 384:
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Embedding vector must be a 384-element numeric sequence"))
            try:
                invalid_vector = any(isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(float(value)) for value in query_embedding)
            except OverflowError:
                invalid_vector = True
            if invalid_vector:
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Embedding vector elements must be finite numbers"))
        try:
            with self._connect() as conn:
                resolved = self._published_dag_snapshot(conn, snapshot)
                if resolved.is_err:
                    return Err(resolved.unwrap_err())
                snap = resolved.unwrap()
                ranked = self._search_rows(query, limit=limit, snapshot=snap,
                                           include_historical=include_historical, subject=subject,
                                           query_embedding=query_embedding)
                if ranked.is_err:
                    return Err(ranked.unwrap_err())
                payload = deepcopy(ranked.unwrap())
                whole = self.get_result(query, snapshot=snap)
                if whole.is_err:
                    return Err(whole.unwrap_err())
                exact = list(payload.get("exact_matches") or ())
                match = whole.unwrap()
                if match.get("found"):
                    card = match["result_card"]
                    direct_subjects = {str(card.get(key) or "").lower() for key in (
                        "primary_subject_key", "primary_subject_code", "descriptive_slug",
                    )}
                    allowed = ResultCard.from_dict(card).matches_subject(subject) or (
                        subject is not None and subject.strip().lower() in direct_subjects
                    )
                    if allowed:
                        exact.insert(0, match)
                ids = list(dict.fromkeys(match["result_card"]["result_id"] for match in exact))
                cards = self._dag_cards_on_conn(conn, snap, ids) if ids else {}
                discharging_ids = list(dict.fromkeys(did for card in cards.values() for did in card["discharged_by"]))
                discharging = self._dag_cards_on_conn(conn, snap, discharging_ids) if discharging_ids else {}
                hydrated, seen = [], set()
                for match in exact:
                    rid = match["result_card"]["result_id"]
                    if rid in seen or rid not in cards:
                        continue
                    seen.add(rid)
                    card = cards[rid]
                    hydrated.append({**match, "snapshot_revision": snap, "result_card": card,
                                     "discharging_results": [discharging[did] for did in card["discharged_by"] if did in discharging]})
                payload["exact_matches"] = hydrated
                payload["snapshot_revision"] = snap
                payload["ranking_method"] = "RRF"
                for key in ("result_card_hits", "chunk_hits"):
                    for hit in payload.get(key, []):
                        hit["bm25_score"] = float(hit["rrf_score"])
                        hit["ranking_method"] = "RRF"
                        hit["bm25_score_is_compatibility_alias"] = True
                return Ok(payload)
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres DAG packet search failed: {exc}"))

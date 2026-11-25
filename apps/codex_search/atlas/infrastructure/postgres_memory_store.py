"""PostgreSQL 16 + pgvector implementation of ResearchMemoryStorePort & DagV2MemoryPort."""

from __future__ import annotations

from contextlib import AbstractContextManager
import json
import math
import re
from typing import Any, Callable, Iterable, Sequence

from apps.codex_search.atlas.domain.models import ExportSummary, SnapshotRevision
from apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result

_VECTOR_DIM = 384
_ID_TOKEN_RE = re.compile(r"\b(?:DER|OWE|TFQ|IMG|SYS|MED|THE|ENG)[-_][0-9]{1,5}\b|\b[A-Za-z0-9_]{4,}\b")
_ID_PREFIX_RE = re.compile(r"^(?:DER|OWE|TFQ|IMG|SYS|MED|THE|ENG)[-_][0-9]{1,5}$", re.IGNORECASE)
_ID_UNDERSCORE_RE = re.compile(r"^(?:DER|OWE|TFQ|IMG|SYS|MED|THE|ENG)_", re.IGNORECASE)
_SLUG_TOKEN_RE = re.compile(r"\b[a-z0-9]+(?:-[a-z0-9]+)+\b")

_SUBJECT_ELIGIBLE_CTE = """
needle AS (
    SELECT NULLIF(lower(btrim(coalesce(%s, ''))), '') AS val
),
eligible_claims AS (
    SELECT cv.claim_id, cv.claim_version
    FROM omega_memory.claim_versions cv
    CROSS JOIN needle nd
    WHERE cv.claim_version = %s
      AND (
          nd.val IS NULL
          OR lower(coalesce(cv.descriptive_slug, '')) = nd.val
          OR lower(coalesce(cv.primary_subject_key, '')) = nd.val
          OR lower(coalesce(cv.primary_subject_code, '')) = nd.val
          OR EXISTS (
              SELECT 1
              FROM omega_memory.claim_subjects cs
              WHERE cs.claim_id = cv.claim_id
                AND cs.claim_version = cv.claim_version
                AND (
                    lower(cs.subject_key) = nd.val
                    OR lower(cs.subject_system) = nd.val
                    OR lower(cs.subject_code) = nd.val
                    OR lower(cs.subject_system || ' ' || cs.subject_code) = nd.val
                    OR lower(cs.subject_system || ':' || cs.subject_code) = nd.val
                    OR position(nd.val IN lower(cs.subject_label)) > 0
                    OR (
                        cs.subject_system = 'MSC2020'
                        AND char_length(nd.val) >= 2
                        AND substring(nd.val FROM 1 FOR 1) ~ '^[0-9]$'
                        AND lower(cs.subject_code) LIKE nd.val || '%%'
                    )
                    OR (
                        cs.subject_system = 'ACM_CCS'
                        AND nd.val ~ '^[0-9]{4,8}$'
                        AND lower(cs.subject_code) LIKE nd.val || '%%'
                    )
                    OR (
                        cs.subject_system = 'MeSH'
                        AND char_length(nd.val) >= 3
                        AND lower(cs.subject_code) LIKE nd.val || '%%'
                    )
                )
          )
      )
)
"""


def _format_vector_literal(vec: Any) -> Result[str, Refusal]:
    if isinstance(vec, (str, bytes, bytearray)) or not isinstance(vec, Sequence):
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Embedding vector must be a 384-element numeric sequence"))
    if len(vec) != _VECTOR_DIM:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Expected {_VECTOR_DIM}-dimensional embedding vector, got {len(vec)}",
            )
        )
    parts: list[str] = []
    for idx, elem in enumerate(vec):
        if isinstance(elem, bool) or not isinstance(elem, (int, float)):
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Embedding vector element at index {idx} must be a finite int or float",
                )
            )
        val = float(elem)
        if not math.isfinite(val):
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Embedding vector element at index {idx} must be finite",
                )
            )
        parts.append(f"{val:.8g}")
    return Ok("[" + ",".join(parts) + "]")


class _TransactionAbort(Exception):
    """Internal control-flow exception ensuring psycopg rolls back conn.transaction() on Refusal."""

    def __init__(self, refusal: Refusal) -> None:
        super().__init__(refusal.message)
        self.refusal = refusal


class PostgresResearchMemoryStore:
    """psycopg 3 adapter backed by `omega_memory.*` (PostgreSQL 16 + pgvector)."""

    def __init__(self, dsn: str) -> None:
        self._dsn = dsn

    def _connect(self) -> Any:
        import psycopg

        return psycopg.connect(self._dsn)

    def resolve_snapshot(self, requested: str | None = None) -> Result[str, Refusal]:
        try:
            with self._connect() as conn:
                if requested is not None:
                    rev_res = SnapshotRevision.parse(requested)
                    if rev_res.is_err:
                        return Err(rev_res.unwrap_err())
                    req = rev_res.unwrap().value
                    rows = conn.execute(
                        """
                        SELECT snapshot_revision
                        FROM omega_memory.snapshots
                        WHERE LOWER(snapshot_revision) LIKE LOWER(%s) || '%%'
                        ORDER BY snapshot_revision ASC
                        """,
                        (req,),
                    ).fetchall()
                    if not rows:
                        return Err(Refusal(AtlasErrorCode.UNKNOWN_SNAPSHOT, f"Unknown snapshot revision: {requested!r}"))
                    if len(rows) > 1:
                        return Err(
                            Refusal(
                                AtlasErrorCode.AMBIGUOUS_SNAPSHOT,
                                f"Ambiguous snapshot prefix {requested!r}: {[r[0] for r in rows]}",
                            )
                        )
                    return Ok(str(rows[0][0]))
                row = conn.execute(
                    """
                    SELECT snapshot_revision
                    FROM omega_memory.snapshots
                    WHERE is_published = TRUE
                    ORDER BY created_at DESC, snapshot_seq DESC, snapshot_revision DESC
                    LIMIT 1
                    """
                ).fetchone()
                if not row:
                    return Err(Refusal(AtlasErrorCode.NO_SNAPSHOTS, "No published snapshots in omega_memory"))
                return Ok(str(row[0]))
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres resolve_snapshot failed: {exc}"))

    def replace_snapshot(
        self,
        summary: ExportSummary,
        cards_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        sections_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        chunks_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
        manifest_stream_factory: Callable[[], AbstractContextManager[Iterable[str]]],
    ) -> Result[dict[str, Any], Refusal]:
        snap = summary.snapshot_revision.value
        try:
            # Pre-parse and pre-validate all card & chunk embeddings BEFORE opening a transaction
            # or executing DELETE FROM omega_memory.snapshots.
            parsed_cards: list[tuple[dict[str, Any], str | None]] = []
            with cards_stream_factory() as card_lines:
                for line in card_lines:
                    if not line.strip():
                        continue
                    c = json.loads(line)
                    card_emb_lit: str | None = None
                    if c.get("embedding") is not None:
                        emb_res = _format_vector_literal(c["embedding"])
                        if emb_res.is_err:
                            return Err(emb_res.unwrap_err())
                        card_emb_lit = emb_res.unwrap()
                    parsed_cards.append((c, card_emb_lit))

            # Consume section/chunk/manifest streams to verify digests even when chunk indexing is deferred
            with sections_stream_factory() as sec_lines:
                for _ in sec_lines:
                    pass

            parsed_chunks: list[tuple[dict[str, Any], str | None]] = []
            with chunks_stream_factory() as chk_lines:
                for line in chk_lines:
                    if not line.strip():
                        continue
                    ck = json.loads(line)
                    ck_emb_lit: str | None = None
                    if ck.get("embedding") is not None:
                        emb_res = _format_vector_literal(ck["embedding"])
                        if emb_res.is_err:
                            return Err(emb_res.unwrap_err())
                        ck_emb_lit = emb_res.unwrap()
                    parsed_chunks.append((ck, ck_emb_lit))

            with manifest_stream_factory() as man_lines:
                for _ in man_lines:
                    pass

            with self._connect() as conn:
                with conn.transaction():
                    conn.execute("DELETE FROM omega_memory.snapshots WHERE snapshot_revision = %s", (snap,))
                    conn.execute(
                        """
                        INSERT INTO omega_memory.snapshots
                        (snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published)
                        VALUES (%s, %s, %s, %s, %s, TRUE)
                        """,
                        (
                            snap,
                            summary.declared_input_scope,
                            summary.total_result_cards,
                            summary.total_exported_sections,
                            summary.total_exported_chunks,
                        ),
                    )
                    cards_count = 0
                    for c, card_emb_lit in parsed_cards:
                        rid = c["result_id"]
                        raw_tax = c.get("subject_taxonomy") or {}
                        prim = raw_tax.get("primary_subject") or {}
                        conn.execute(
                            """
                            INSERT INTO omega_memory.claim_versions (
                                claim_id, claim_version, code, title, layer, bucket, status_detail,
                                effective_status, tripartite_classification, human_reviewed,
                                human_review_record, verification_types, evidence_state, statement,
                                holds_on, defines_terms, discharged_by, lean_module, lean_file,
                                lean_theorems, lean_receipt, rust_checks, doc_refs,
                                receipt_binding_scope, counterexamples, primary_subject_key,
                                primary_subject_code, claim_role, descriptive_slug, subject_taxonomy,
                                outgoing_edge_ids, incoming_edge_ids, gate_status, statement_sha256,
                                node_revision, content_sha256, embedding
                            ) VALUES (
                                %s, %s, %s, %s, %s, %s, %s, %s, %s, %s,
                                %s::jsonb, %s, %s::jsonb, %s, %s, %s, %s, %s, %s,
                                %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s::jsonb,
                                %s, %s, %s, %s, %s, %s, %s::vector
                            )
                            """,
                            (
                                rid,
                                snap,
                                c.get("code", ""),
                                c.get("title", ""),
                                c.get("layer", ""),
                                c.get("bucket", ""),
                                c.get("status_detail", ""),
                                c.get("effective_status", ""),
                                c.get("tripartite_classification", "UNCLASSIFIED"),
                                bool(c.get("human_reviewed", False)),
                                json.dumps(c.get("human_review_record")) if c.get("human_review_record") else None,
                                list(c.get("verification_types") or ()),
                                json.dumps(c.get("evidence_state") or {}),
                                c.get("statement", ""),
                                list(c.get("holds_on") or ()),
                                list(c.get("defines_terms") or ()),
                                list(c.get("discharged_by") or ()),
                                c.get("lean_module"),
                                c.get("lean_file"),
                                list(c.get("lean_theorems") or ()),
                                c.get("lean_receipt"),
                                list(c.get("rust_checks") or ()),
                                list(c.get("doc_refs") or ()),
                                c.get("receipt_binding_scope", ""),
                                list(c.get("counterexamples_and_excluded_scope") or ()),
                                c.get("primary_subject_key") or prim.get("key"),
                                c.get("primary_subject_code") or prim.get("code"),
                                c.get("claim_role") or raw_tax.get("claim_role"),
                                c.get("descriptive_slug") or raw_tax.get("descriptive_slug"),
                                json.dumps(raw_tax) if raw_tax else None,
                                list(c.get("outgoing_edge_ids") or ()),
                                list(c.get("incoming_edge_ids") or ()),
                                str(c.get("gate_status", "LEGACY_UNATTESTED")),
                                c.get("statement_sha256"),
                                int(c.get("revision", 1)),
                                c.get("content_sha256", ""),
                                card_emb_lit,
                            ),
                        )
                        if prim and prim.get("key"):
                            conn.execute(
                                """
                                INSERT INTO omega_memory.claim_subjects (
                                    claim_id, claim_version, subject_role, subject_key,
                                    subject_system, subject_code, subject_label
                                ) VALUES (%s, %s, 'primary', %s, %s, %s, %s)
                                ON CONFLICT DO NOTHING
                                """,
                                (
                                    rid,
                                    snap,
                                    prim.get("key", ""),
                                    prim.get("system", ""),
                                    prim.get("code", ""),
                                    prim.get("label", ""),
                                ),
                            )
                        for sec in raw_tax.get("secondary_subjects") or ():
                            if sec.get("key"):
                                conn.execute(
                                    """
                                    INSERT INTO omega_memory.claim_subjects (
                                        claim_id, claim_version, subject_role, subject_key,
                                        subject_system, subject_code, subject_label
                                    ) VALUES (%s, %s, 'secondary', %s, %s, %s, %s)
                                    ON CONFLICT DO NOTHING
                                    """,
                                    (
                                        rid,
                                        snap,
                                        sec.get("key", ""),
                                        sec.get("system", ""),
                                        sec.get("code", ""),
                                        sec.get("label", ""),
                                    ),
                                )
                        cards_count += 1

                    chk_count = 0
                    for ck, ck_emb_lit in parsed_chunks:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.retrieval_chunks (
                                chunk_id, snapshot_revision, parent_section_id, doc_id,
                                chunk_ordinal, total_chunks_in_section, is_continuation,
                                continuation_of_chunk, source_path, source_blob_sha256,
                                source_category, role, edition, section_status,
                                line_start, line_end, asserted_claims, mentioned_claims,
                                holds_on, word_count, embedding_text_sha256, record_sha256,
                                raw_body, text, embedding
                            ) VALUES (
                                %s, %s, %s, %s, %s, %s, %s, %s, %s, %s,
                                %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s::vector
                            )
                            """,
                            (
                                ck["chunk_id"],
                                snap,
                                ck["parent_section_id"],
                                ck["doc_id"],
                                ck["chunk_ordinal"],
                                ck["total_chunks_in_section"],
                                bool(ck.get("is_continuation", False)),
                                ck.get("continuation_of_chunk"),
                                ck["source_path"],
                                ck["source_blob_sha256"],
                                ck["source_category"],
                                ck["role"],
                                ck["edition"],
                                ck["section_status"],
                                ck["line_span"][0],
                                ck["line_span"][1],
                                list(ck.get("asserted_claims") or ()),
                                list(ck.get("mentioned_claims") or ()),
                                list(ck.get("holds_on") or ()),
                                ck["word_count"],
                                ck["embedding_text_sha256"],
                                ck["record_sha256"],
                                ck.get("raw_body", ""),
                                ck["text"],
                                ck_emb_lit,
                            ),
                        )
                        chk_count += 1
            return Ok(
                {
                    "dsn": self._dsn,
                    "snapshot_revision": snap,
                    "result_cards_indexed": cards_count,
                    "chunks_indexed": chk_count,
                }
            )
        except _TransactionAbort as abort:
            return Err(abort.refusal)
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres replace_snapshot failed: {exc}"))

    def upsert_dag_v2_snapshot(
        self,
        snapshot_revision: str,
        subject_systems: Iterable[dict[str, Any]],
        edges: Iterable[dict[str, Any]],
        terms_docs: Iterable[dict[str, Any]],
        locators: Iterable[dict[str, Any]],
        gate_receipts: Iterable[dict[str, Any]],
        storage_objects: Iterable[dict[str, Any]],
    ) -> Result[dict[str, Any], Refusal]:
        counts = {
            "subject_systems": 0,
            "edges": 0,
            "terms_docs": 0,
            "locators": 0,
            "gate_receipts": 0,
            "storage_objects": 0,
        }
        try:
            with self._connect() as conn:
                with conn.transaction():
                    for sys_row in subject_systems:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.subject_systems
                            (system, domain, label, url, code_pattern, cross_domain_default_edge)
                            VALUES (%s, %s, %s, %s, %s, %s)
                            ON CONFLICT (system) DO UPDATE SET
                                domain = EXCLUDED.domain,
                                label = EXCLUDED.label,
                                url = EXCLUDED.url,
                                code_pattern = EXCLUDED.code_pattern,
                                cross_domain_default_edge = EXCLUDED.cross_domain_default_edge
                            """,
                            (
                                sys_row["system"],
                                sys_row["domain"],
                                sys_row["label"],
                                sys_row.get("url"),
                                sys_row.get("code_pattern"),
                                sys_row.get("cross_domain_default_edge", "motivates_bridge"),
                            ),
                        )
                        counts["subject_systems"] += 1
                    for e in edges:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.edge_transitions (
                                edge_id, snapshot_revision, from_id, to_id, kind, is_deductive,
                                premise_group_ids, terms_applied, gate_status, gate_receipt_sha256,
                                note, note_sha256
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                            ON CONFLICT (edge_id, snapshot_revision) DO UPDATE SET
                                gate_status = EXCLUDED.gate_status,
                                gate_receipt_sha256 = EXCLUDED.gate_receipt_sha256,
                                terms_applied = EXCLUDED.terms_applied,
                                note = EXCLUDED.note
                            """,
                            (
                                e["edge_id"],
                                snapshot_revision,
                                e["from_id"],
                                e["to_id"],
                                e["kind"],
                                bool(e.get("is_deductive", e["kind"] != "motivates_bridge")),
                                list(e.get("premise_group_ids") or ()),
                                list(e.get("terms_applied") or ()),
                                e.get("gate_status", "LEGACY_UNATTESTED"),
                                e.get("gate_receipt_sha256"),
                                e.get("note", ""),
                                e.get("note_sha256"),
                            ),
                        )
                        counts["edges"] += 1
                    for d in terms_docs:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.edge_terms_docs (
                                doc_id, edge_id, snapshot_revision, title, rule_ids, terms_applied,
                                rationale, countermodels_and_excluded_scope, witness_locators,
                                approval_status, doc_sha256, reviewer_ref
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s::jsonb, %s, %s, %s)
                            ON CONFLICT (doc_id, edge_id, snapshot_revision) DO UPDATE SET
                                approval_status = EXCLUDED.approval_status,
                                doc_sha256 = EXCLUDED.doc_sha256
                            """,
                            (
                                d["doc_id"],
                                d["edge_id"],
                                snapshot_revision,
                                d["title"],
                                list(d.get("rule_ids") or ()),
                                list(d.get("terms_applied") or ()),
                                d["rationale"],
                                list(d.get("countermodels_and_excluded_scope") or ()),
                                json.dumps(d.get("witness_locators") or ()),
                                d.get("approval_status", "PENDING"),
                                d["doc_sha256"],
                                d.get("reviewer_ref"),
                            ),
                        )
                        counts["terms_docs"] += 1
                    for loc in locators:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.artifact_locators (
                                snapshot_revision, target_kind, target_id, locator_ordinal, kind, role,
                                locator_payload, health_status, content_sha256, is_truncated,
                                body_omitted, head_excerpt, byte_size, storage_key
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s::jsonb, %s, %s, %s, %s, %s, %s, %s)
                            ON CONFLICT (snapshot_revision, target_kind, target_id, locator_ordinal) DO UPDATE SET
                                health_status = EXCLUDED.health_status,
                                is_truncated = EXCLUDED.is_truncated,
                                body_omitted = EXCLUDED.body_omitted,
                                head_excerpt = EXCLUDED.head_excerpt
                            """,
                            (
                                snapshot_revision,
                                loc["target_kind"],
                                loc["target_id"],
                                int(loc["locator_ordinal"]),
                                loc["kind"],
                                loc["role"],
                                json.dumps(loc.get("locator_payload") or {}),
                                loc.get("health_status", "UNVERIFIED_EXTERNAL"),
                                loc.get("content_sha256"),
                                bool(loc.get("is_truncated", False)),
                                bool(loc.get("body_omitted", False)),
                                loc.get("head_excerpt"),
                                loc.get("byte_size"),
                                loc.get("storage_key"),
                            ),
                        )
                        counts["locators"] += 1
                    for rec in gate_receipts:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.gate_receipts (
                                snapshot_revision, target_kind, target_id, schema_version,
                                status, mode, checks, receipt_sha256, evaluated_at_utc
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s::jsonb, %s, %s)
                            ON CONFLICT (snapshot_revision, target_kind, target_id) DO UPDATE SET
                                status = EXCLUDED.status,
                                checks = EXCLUDED.checks,
                                receipt_sha256 = EXCLUDED.receipt_sha256
                            """,
                            (
                                snapshot_revision,
                                rec["target_kind"],
                                rec["target_id"],
                                rec["schema_version"],
                                rec["status"],
                                rec.get("mode"),
                                json.dumps(rec.get("checks") or []),
                                rec["receipt_sha256"],
                                rec["evaluated_at_utc"],
                            ),
                        )
                        counts["gate_receipts"] += 1
                    for sto in storage_objects:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.storage_objects (
                                object_sha256, storage_key, original_path, media_type, size_bytes,
                                source_category, body_omitted, is_truncated, head_excerpt, head_excerpt_bytes
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                            ON CONFLICT (object_sha256) DO NOTHING
                            """,
                            (
                                sto["object_sha256"],
                                sto["storage_key"],
                                sto["original_path"],
                                sto.get("media_type", "text/plain"),
                                int(sto["size_bytes"]),
                                sto.get("source_category", "dag_v2_locator"),
                                bool(sto.get("body_omitted", False)),
                                bool(sto.get("is_truncated", False)),
                                sto.get("head_excerpt"),
                                int(sto.get("head_excerpt_bytes", 0)),
                            ),
                        )
                        counts["storage_objects"] += 1
            return Ok(counts)
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres upsert_dag_v2_snapshot failed: {exc}"))

    def search(
        self,
        query: str,
        limit: int = 10,
        snapshot: str | None = None,
        include_historical: bool = False,
        subject: str | None = None,
        query_embedding: Sequence[float] | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        if type(limit) is not int or limit < 0:
            return Err(Refusal(AtlasErrorCode.INVALID_LIMIT, "Search limit must be a non-negative integer"))
        vec_literal: str | None = None
        if query_embedding is not None:
            vec_res = _format_vector_literal(query_embedding)
            if vec_res.is_err:
                return Err(vec_res.unwrap_err())
            vec_literal = vec_res.unwrap()

        try:
            with self._connect() as conn:
                snap_res = self.resolve_snapshot(snapshot)
                if snap_res.is_err:
                    return snap_res  # type: ignore[return-value]
                snap = snap_res.unwrap()
                rows = conn.execute(
                    """
                    SELECT claim_id, claim_version, title, effective_status,
                           primary_subject_code, descriptive_slug, verification_types,
                           holds_on, discharged_by, rrf_score
                    FROM omega_memory.hybrid_search_claims_filtered(%s, %s::vector, %s, %s, %s, 60)
                    """,
                    (query, vec_literal, snap, subject, limit),
                ).fetchall()
                hits = [
                    {
                        "result_id": r[0],
                        "claim_version": r[1],
                        "title": r[2],
                        "effective_status": r[3],
                        "primary_subject_code": r[4],
                        "descriptive_slug": r[5],
                        "verification_types": list(r[6] or ()),
                        "holds_on": list(r[7] or ()),
                        "discharged_by": list(r[8] or ()),
                        "rrf_score": float(r[9]),
                    }
                    for r in rows
                ]

                cand_tokens = _ID_TOKEN_RE.findall(query)
                for slug_tok in _SLUG_TOKEN_RE.findall(query.lower()):
                    if not _ID_PREFIX_RE.match(slug_tok):
                        cand_tokens.append(slug_tok)
                norm_tokens: list[str] = []
                seen_norm: set[str] = set()
                for tok in cand_tokens:
                    nt = tok.replace("_", "-") if _ID_UNDERSCORE_RE.match(tok) else tok
                    if nt.lower() not in seen_norm:
                        seen_norm.add(nt.lower())
                        norm_tokens.append(nt)

                exact_matches: list[dict[str, Any]] = []
                if norm_tokens:
                    upper_tokens = [t.upper() for t in norm_tokens]
                    lower_tokens = [t.lower() for t in norm_tokens]
                    exact_rows = conn.execute(
                        f"""
                        WITH {_SUBJECT_ELIGIBLE_CTE}
                        SELECT cv.claim_id, cv.claim_version, cv.code, cv.title, cv.layer,
                               cv.bucket, cv.status_detail, cv.effective_status, cv.statement,
                               cv.holds_on, cv.defines_terms, cv.discharged_by,
                               cv.verification_types, cv.primary_subject_code,
                               cv.descriptive_slug, cv.subject_taxonomy
                        FROM omega_memory.claim_versions cv
                        JOIN eligible_claims ec
                          ON ec.claim_id = cv.claim_id AND ec.claim_version = cv.claim_version
                        WHERE UPPER(cv.claim_id) = ANY(%s)
                           OR UPPER(cv.code) = ANY(%s)
                           OR LOWER(coalesce(cv.descriptive_slug, '')) = ANY(%s)
                        ORDER BY cv.claim_id ASC
                        """,
                        (subject, snap, upper_tokens, upper_tokens, lower_tokens),
                    ).fetchall()
                    by_id: dict[str, tuple[Any, ...]] = {}
                    by_code: dict[str, tuple[Any, ...]] = {}
                    by_slug: dict[str, tuple[Any, ...]] = {}
                    for er in exact_rows:
                        by_id[str(er[0]).upper()] = er
                        by_code[str(er[2]).upper()] = er
                        if er[14]:
                            by_slug[str(er[14]).lower()] = er
                    seen_exact_ids: set[str] = set()
                    for nt in norm_tokens:
                        matched_via = ""
                        rec = by_id.get(nt.upper())
                        if rec is not None:
                            matched_via = "result_id"
                        elif nt.upper() in by_code:
                            rec = by_code[nt.upper()]
                            matched_via = "code"
                        elif nt.lower() in by_slug:
                            rec = by_slug[nt.lower()]
                            matched_via = "descriptive_slug"
                        if rec is not None and str(rec[0]) not in seen_exact_ids:
                            seen_exact_ids.add(str(rec[0]))
                            exact_matches.append(
                                {
                                    "found": True,
                                    "matched_via": matched_via,
                                    "result_card": {
                                        "result_id": rec[0],
                                        "claim_version": rec[1],
                                        "code": rec[2],
                                        "title": rec[3],
                                        "layer": rec[4],
                                        "bucket": rec[5],
                                        "status_detail": rec[6],
                                        "effective_status": rec[7],
                                        "statement": rec[8],
                                        "holds_on": list(rec[9] or ()),
                                        "defines_terms": list(rec[10] or ()),
                                        "discharged_by": list(rec[11] or ()),
                                        "verification_types": list(rec[12] or ()),
                                        "primary_subject_code": rec[13],
                                        "descriptive_slug": rec[14],
                                        "subject_taxonomy": rec[15],
                                    },
                                    "discharging_results": [],
                                }
                            )

                chunk_hits: list[dict[str, Any]] = []
                if limit > 0:
                    inc_hist = bool(include_historical)
                    chunk_rows = conn.execute(
                        f"""
                        WITH {_SUBJECT_ELIGIBLE_CTE},
                        filtered_chunks AS (
                            SELECT rc.*
                            FROM omega_memory.retrieval_chunks rc
                            CROSS JOIN needle nd
                            WHERE rc.snapshot_revision = %s
                              AND rc.role <> 'generated_index'
                              AND (%s = TRUE OR rc.edition NOT IN ('tfqm_pinned', 'archive_snapshot', 'recovered_source'))
                              AND (
                                  nd.val IS NULL
                                  OR EXISTS (
                                      SELECT 1
                                      FROM eligible_claims ec
                                      WHERE ec.claim_id = ANY(rc.asserted_claims)
                                  )
                              )
                        ),
                        fts AS (
                            SELECT
                                fc.chunk_id,
                                ROW_NUMBER() OVER (
                                    ORDER BY ts_rank_cd(fc.fts_doc, websearch_to_tsquery('english', %s)) DESC, fc.chunk_id ASC
                                ) AS rnk
                            FROM filtered_chunks fc
                            WHERE NULLIF(btrim(coalesce(%s, '')), '') IS NOT NULL
                              AND btrim(%s) <> '*'
                              AND fc.fts_doc @@ websearch_to_tsquery('english', %s)
                            ORDER BY ts_rank_cd(fc.fts_doc, websearch_to_tsquery('english', %s)) DESC, fc.chunk_id ASC
                            LIMIT GREATEST(%s * 4, 20)
                        ),
                        vec AS (
                            SELECT
                                fc.chunk_id,
                                ROW_NUMBER() OVER (
                                    ORDER BY fc.embedding <=> %s::vector, fc.chunk_id ASC
                                ) AS rnk
                            FROM filtered_chunks fc
                            WHERE %s::vector IS NOT NULL
                              AND fc.embedding IS NOT NULL
                            ORDER BY fc.embedding <=> %s::vector, fc.chunk_id ASC
                            LIMIT GREATEST(%s * 4, 20)
                        ),
                        combined AS (
                            SELECT
                                COALESCE(fts.chunk_id, vec.chunk_id) AS cid,
                                COALESCE(1.0 / (60 + fts.rnk), 0.0) + COALESCE(1.0 / (60 + vec.rnk), 0.0) AS score
                            FROM fts
                            FULL OUTER JOIN vec ON fts.chunk_id = vec.chunk_id
                        ),
                        deduped AS (
                            SELECT
                                fc.chunk_id,
                                fc.parent_section_id,
                                fc.source_path,
                                fc.line_start,
                                fc.line_end,
                                fc.source_blob_sha256,
                                fc.source_category,
                                fc.edition,
                                fc.role,
                                fc.section_status,
                                fc.asserted_claims,
                                fc.mentioned_claims,
                                fc.holds_on,
                                fc.word_count,
                                fc.embedding_text_sha256,
                                fc.text,
                                combined.score AS rrf_score,
                                ROW_NUMBER() OVER (
                                    PARTITION BY fc.embedding_text_sha256
                                    ORDER BY combined.score DESC, fc.chunk_id ASC
                                ) AS dedup_rn
                            FROM combined
                            JOIN filtered_chunks fc ON fc.chunk_id = combined.cid
                        )
                        SELECT chunk_id, parent_section_id, source_path, line_start, line_end,
                               source_blob_sha256, source_category, edition, role, section_status,
                               asserted_claims, mentioned_claims, holds_on, word_count,
                               embedding_text_sha256, text, rrf_score
                        FROM deduped
                        WHERE dedup_rn = 1
                        ORDER BY rrf_score DESC, chunk_id ASC
                        LIMIT %s
                        """,
                        (
                            subject,
                            snap,
                            snap,
                            inc_hist,
                            query,
                            query,
                            query,
                            query,
                            query,
                            limit,
                            vec_literal,
                            vec_literal,
                            vec_literal,
                            limit,
                            limit,
                        ),
                    ).fetchall()
                    chunk_hits = [
                        {
                            "chunk_id": cr[0],
                            "parent_section_id": cr[1],
                            "source_path": cr[2],
                            "line_span": [int(cr[3]), int(cr[4])],
                            "source_blob_sha256": cr[5],
                            "source_category": cr[6],
                            "edition": cr[7],
                            "role": cr[8],
                            "section_status": cr[9],
                            "asserted_claims": list(cr[10] or ()),
                            "mentioned_claims": list(cr[11] or ()),
                            "holds_on": list(cr[12] or ()),
                            "word_count": int(cr[13]),
                            "embedding_text_sha256": cr[14],
                            "text": cr[15],
                            "rrf_score": float(cr[16]),
                        }
                        for cr in chunk_rows
                    ]

                return Ok(
                    {
                        "query": query,
                        "snapshot_revision": snap,
                        "include_historical": include_historical,
                        "subject_filter": subject,
                        "exact_matches": exact_matches,
                        "result_card_hits": hits,
                        "chunk_hits": chunk_hits,
                    }
                )
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres search failed: {exc}"))

    def get_edge(self, edge_id: str, snapshot: str | None = None) -> Result[dict[str, Any] | None, Refusal]:
        snap_res = self.resolve_snapshot(snapshot)
        if snap_res.is_err:
            return Err(snap_res.unwrap_err())
        snap = snap_res.unwrap()
        try:
            with self._connect() as conn:
                row = conn.execute(
                    """
                    SELECT edge_id, from_id, to_id, kind, is_deductive, premise_group_ids,
                           terms_applied, gate_status, gate_receipt_sha256, note, note_sha256
                    FROM omega_memory.edge_transitions
                    WHERE snapshot_revision = %s AND edge_id = %s
                    """,
                    (snap, edge_id),
                ).fetchone()
                if not row:
                    return Ok(None)
                docs = conn.execute(
                    """
                    SELECT doc_id, title, rule_ids, terms_applied, rationale,
                           countermodels_and_excluded_scope, witness_locators, approval_status,
                           doc_sha256, reviewer_ref
                    FROM omega_memory.edge_terms_docs
                    WHERE snapshot_revision = %s AND edge_id = %s
                    ORDER BY doc_id ASC
                    """,
                    (snap, edge_id),
                ).fetchall()
                return Ok(
                    {
                        "snapshot_revision": snap,
                        "edge_id": row[0],
                        "from_id": row[1],
                        "to_id": row[2],
                        "kind": row[3],
                        "is_deductive": bool(row[4]),
                        "premise_group_ids": list(row[5] or ()),
                        "terms_applied": list(row[6] or ()),
                        "gate_status": row[7],
                        "gate_receipt_sha256": row[8],
                        "note": row[9],
                        "note_sha256": row[10],
                        "edge_terms_docs": [
                            {
                                "doc_id": d[0],
                                "title": d[1],
                                "rule_ids": list(d[2] or ()),
                                "terms_applied": list(d[3] or ()),
                                "rationale": d[4],
                                "countermodels_and_excluded_scope": list(d[5] or ()),
                                "witness_locators": d[6],
                                "approval_status": d[7],
                                "doc_sha256": d[8],
                                "reviewer_ref": d[9],
                            }
                            for d in docs
                        ],
                    }
                )
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres get_edge failed: {exc}"))

    def list_node_edges(
        self, node_id: str, snapshot: str | None = None, include_non_deductive: bool = True
    ) -> Result[dict[str, Any], Refusal]:
        snap_res = self.resolve_snapshot(snapshot)
        if snap_res.is_err:
            return Err(snap_res.unwrap_err())
        snap = snap_res.unwrap()
        try:
            with self._connect() as conn:
                clause = "" if include_non_deductive else "AND is_deductive = TRUE"
                out_rows = conn.execute(
                    f"""
                    SELECT edge_id, from_id, to_id, kind, is_deductive, terms_applied, gate_status, note
                    FROM omega_memory.edge_transitions
                    WHERE snapshot_revision = %s AND from_id = %s {clause}
                    ORDER BY edge_id ASC
                    """,
                    (snap, node_id),
                ).fetchall()
                in_rows = conn.execute(
                    f"""
                    SELECT edge_id, from_id, to_id, kind, is_deductive, terms_applied, gate_status, note
                    FROM omega_memory.edge_transitions
                    WHERE snapshot_revision = %s AND to_id = %s {clause}
                    ORDER BY edge_id ASC
                    """,
                    (snap, node_id),
                ).fetchall()
                fmt = lambda r: {
                    "edge_id": r[0],
                    "from_id": r[1],
                    "to_id": r[2],
                    "kind": r[3],
                    "is_deductive": bool(r[4]),
                    "terms_applied": list(r[5] or ()),
                    "gate_status": r[6],
                    "note": r[7],
                }
                return Ok(
                    {
                        "snapshot_revision": snap,
                        "node_id": node_id,
                        "outgoing": [fmt(r) for r in out_rows],
                        "incoming": [fmt(r) for r in in_rows],
                    }
                )
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres list_node_edges failed: {exc}"))

    def get_artifact_locators(
        self, target_id: str, target_kind: str = "node", snapshot: str | None = None
    ) -> Result[list[dict[str, Any]], Refusal]:
        snap_res = self.resolve_snapshot(snapshot)
        if snap_res.is_err:
            return Err(snap_res.unwrap_err())
        snap = snap_res.unwrap()
        try:
            with self._connect() as conn:
                rows = conn.execute(
                    """
                    SELECT locator_ordinal, kind, role, locator_payload, health_status,
                           content_sha256, is_truncated, body_omitted, head_excerpt, byte_size, storage_key
                    FROM omega_memory.artifact_locators
                    WHERE snapshot_revision = %s AND target_kind = %s AND target_id = %s
                    ORDER BY locator_ordinal ASC
                    """,
                    (snap, target_kind, target_id),
                ).fetchall()
                return Ok(
                    [
                        {
                            "locator_ordinal": r[0],
                            "kind": r[1],
                            "role": r[2],
                            "locator_payload": r[3],
                            "health_status": r[4],
                            "content_sha256": r[5],
                            "is_truncated": bool(r[6]),
                            "body_omitted": bool(r[7]),
                            "head_excerpt": r[8],
                            "byte_size": r[9],
                            "storage_key": r[10],
                        }
                        for r in rows
                    ]
                )
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres get_artifact_locators failed: {exc}"))

    def get_gate_receipt(
        self, target_id: str, target_kind: str = "node", snapshot: str | None = None
    ) -> Result[dict[str, Any] | None, Refusal]:
        snap_res = self.resolve_snapshot(snapshot)
        if snap_res.is_err:
            return Err(snap_res.unwrap_err())
        snap = snap_res.unwrap()
        try:
            with self._connect() as conn:
                row = conn.execute(
                    """
                    SELECT schema_version, status, mode, checks, receipt_sha256, evaluated_at_utc
                    FROM omega_memory.gate_receipts
                    WHERE snapshot_revision = %s AND target_kind = %s AND target_id = %s
                    """,
                    (snap, target_kind, target_id),
                ).fetchone()
                if not row:
                    return Ok(None)
                return Ok(
                    {
                        "snapshot_revision": snap,
                        "target_kind": target_kind,
                        "target_id": target_id,
                        "schema_version": row[0],
                        "status": row[1],
                        "mode": row[2],
                        "checks": row[3],
                        "receipt_sha256": row[4],
                        "evaluated_at_utc": row[5],
                    }
                )
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres get_gate_receipt failed: {exc}"))

    def list_subject_systems(self) -> Result[list[dict[str, Any]], Refusal]:
        try:
            with self._connect() as conn:
                rows = conn.execute(
                    "SELECT system, domain, label, url, code_pattern, cross_domain_default_edge FROM omega_memory.subject_systems ORDER BY system ASC"
                ).fetchall()
                return Ok(
                    [
                        {
                            "system": r[0],
                            "domain": r[1],
                            "label": r[2],
                            "url": r[3],
                            "code_pattern": r[4],
                            "cross_domain_default_edge": r[5],
                        }
                        for r in rows
                    ]
                )
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"Postgres list_subject_systems failed: {exc}"))

"""PostgreSQL / Supabase adapter implementing PostgresMemorySyncPort via psycopg."""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any

from apps.codex_search.atlas.domain.models import ExportSummary, SubjectClassification
from apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result

DEFAULT_PG_SCHEMA_PATH = Path(__file__).resolve().parents[1] / "supabase_research_memory_schema.sql"


def _format_pgvector(vec: list[float] | None) -> str | None:
    if vec is None:
        return None
    if not all(math.isfinite(x) for x in vec):
        raise ValueError("Vector contains non-finite float value")
    return "[" + ",".join(f"{x:.8g}" for x in vec) + "]"


def _parse_pgvector_text(raw: str | None) -> list[float] | None:
    if not raw:
        return None
    inner = raw.strip()
    if inner.startswith("[") and inner.endswith("]"):
        inner = inner[1:-1]
    if not inner:
        return []
    return [float(part) for part in inner.split(",")]


def _batch_insert(cur: Any, sql: str, rows: list[tuple[Any, ...]], batch_size: int = 500) -> None:
    for start in range(0, len(rows), batch_size):
        cur.executemany(sql, rows[start : start + batch_size])


class PsycopgPostgresMemorySync:
    """Atomic snapshot synchronization into PostgreSQL / Supabase `omega_memory.*`."""

    def __init__(self, postgres_uri: str, schema_path: Path | None = None) -> None:
        self._postgres_uri = postgres_uri.strip()
        self._schema_path = Path(schema_path).resolve() if schema_path else DEFAULT_PG_SCHEMA_PATH

    def _connect(self, autocommit: bool = False) -> Any:
        if not self._postgres_uri:
            raise ValueError("PostgreSQL connection URI is empty")
        import psycopg

        return psycopg.connect(self._postgres_uri, autocommit=autocommit, connect_timeout=20)

    def apply_schema(self) -> Result[None, Refusal]:
        try:
            import psycopg
        except ImportError as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"psycopg is required for PostgreSQL sync: {exc}"))
        try:
            sql_text = self._schema_path.read_text(encoding="utf-8")
            with self._connect(autocommit=True) as conn:
                conn.execute("SET statement_timeout = '0'")
                conn.execute(sql_text)
            return Ok(None)
        except (psycopg.Error, OSError, ValueError, TypeError) as exc:
            return Err(
                Refusal(
                    AtlasErrorCode.STORAGE_ERROR,
                    f"Failed to apply PostgreSQL schema from {self._schema_path.name}: {exc}",
                )
            )

    def fetch_cached_claim_embeddings(self, content_hashes: list[str]) -> Result[dict[str, list[float]], Refusal]:
        if not content_hashes:
            return Ok({})
        try:
            import psycopg
        except ImportError as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"psycopg is required for PostgreSQL sync: {exc}"))
        try:
            with self._connect(autocommit=True) as conn:
                rows = conn.execute(
                    """
                    SELECT DISTINCT ON (content_sha256) content_sha256, embedding::text
                      FROM omega_memory.claim_versions
                     WHERE embedding IS NOT NULL
                       AND content_sha256 = ANY(%s)
                     ORDER BY content_sha256, claim_version DESC
                    """,
                    (content_hashes,),
                ).fetchall()
            out: dict[str, list[float]] = {}
            for digest, raw_vec in rows:
                parsed = _parse_pgvector_text(raw_vec)
                if parsed is not None:
                    out[str(digest)] = parsed
            return Ok(out)
        except (psycopg.Error, OSError, ValueError, TypeError) as exc:
            return Err(
                Refusal(
                    AtlasErrorCode.STORAGE_ERROR,
                    f"Failed to query cached claim embeddings: {exc}",
                )
            )

    def sync_snapshot(
        self,
        summary: ExportSummary,
        cards: list[dict[str, Any]],
        content_hashes_by_claim_id: dict[str, str],
        embeddings_by_claim_id: dict[str, list[float]],
        chunks: list[dict[str, Any]] | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        snap = summary.snapshot_revision.value
        valid_claim_ids = {str(c["result_id"]) for c in cards}

        term_rows_by_id: dict[str, tuple[str, str, str | None, str, str, str | None, str]] = {}
        claim_rows: list[tuple[Any, ...]] = []
        subject_rows_by_pk: dict[tuple[str, str, str, str], tuple[str, str, str, str, str, str, str]] = {}
        claim_term_rows_by_pk: dict[tuple[str, str, str, str, str], tuple[str, str, str, str, str]] = {}
        step_rows_by_pk: dict[tuple[str, str], tuple[Any, ...]] = {}
        premise_rows_by_pk: dict[tuple[str, str, str, str, str], tuple[Any, ...]] = {}
        motivation_rows_by_pk: dict[tuple[str, str, str, str, str], tuple[Any, ...]] = {}
        evidence_rows_by_pk: dict[tuple[str, str], tuple[Any, ...]] = {}
        skipped_dangling_premises = 0
        skipped_dangling_motivations = 0

        for card in cards:
            rid = str(card["result_id"])
            holds_on_defs = card.get("holds_on_definitions") or {}
            if isinstance(holds_on_defs, dict):
                for term_id_raw, tdef in holds_on_defs.items():
                    tid = str(term_id_raw).strip()
                    if not tid or tid in term_rows_by_id:
                        continue
                    tdict = tdef if isinstance(tdef, dict) else {}
                    title = str(tdict.get("title") or tid)
                    stmt = str(tdict.get("statement") or tdict.get("definition_statement") or title)
                    def_claim = tdict.get("defined_by") or tdict.get("defining_claim_id")
                    scope_notes = tdict.get("scope_notes")
                    t_sha = hashlib.sha256(f"{tid}\n{title}\n{stmt}".encode()).hexdigest()
                    term_rows_by_id[tid] = (
                        tid,
                        snap,
                        str(def_claim) if def_claim else None,
                        title,
                        stmt,
                        str(scope_notes) if scope_notes else None,
                        t_sha,
                    )

            for tid_raw in list(card.get("holds_on") or ()) + list(card.get("defines_terms") or ()):
                tid = str(tid_raw).strip()
                if tid and tid not in term_rows_by_id:
                    t_sha = hashlib.sha256(tid.encode("utf-8")).hexdigest()
                    term_rows_by_id[tid] = (tid, snap, None, tid, tid, None, t_sha)

            raw_tax = card.get("subject_taxonomy")
            tax_obj = SubjectClassification.from_dict(raw_tax) if isinstance(raw_tax, dict) else None
            prim = tax_obj.primary_subject if tax_obj is not None else None

            vec = embeddings_by_claim_id.get(rid)
            claim_rows.append(
                (
                    rid,
                    snap,
                    str(card.get("code") or ""),
                    str(card.get("title") or ""),
                    str(card.get("layer") or ""),
                    str(card.get("bucket") or ""),
                    str(card.get("status_detail") or ""),
                    str(card.get("effective_status") or ""),
                    str(card.get("tripartite_classification") or "UNCLASSIFIED"),
                    bool(card.get("human_reviewed", False)),
                    json.dumps(card["human_review_record"]) if card.get("human_review_record") is not None else None,
                    [str(x) for x in (card.get("verification_types") or ())],
                    json.dumps(card.get("evidence_state") or {}),
                    str(card.get("statement") or ""),
                    [str(x) for x in (card.get("holds_on") or ())],
                    [str(x) for x in (card.get("defines_terms") or ())],
                    [str(x) for x in (card.get("discharged_by") or ())],
                    card.get("lean_module"),
                    card.get("lean_file"),
                    [str(x) for x in (card.get("lean_theorems") or ())],
                    card.get("lean_receipt"),
                    [str(x) for x in (card.get("rust_checks") or ())],
                    [str(x) for x in (card.get("doc_refs") or ())],
                    str(card.get("receipt_binding_scope") or ""),
                    [str(x) for x in (card.get("counterexamples_and_excluded_scope") or ())],
                    prim.key if prim is not None else None,
                    prim.code if prim is not None else None,
                    tax_obj.claim_role if tax_obj is not None else None,
                    tax_obj.descriptive_slug if tax_obj is not None else None,
                    json.dumps(raw_tax) if isinstance(raw_tax, dict) else None,
                    content_hashes_by_claim_id[rid],
                    _format_pgvector(vec),
                )
            )

            if tax_obj is not None:
                for subj in tax_obj.all_subjects():
                    pk = (rid, snap, subj.role, subj.key)
                    subject_rows_by_pk[pk] = (
                        rid,
                        snap,
                        subj.role,
                        subj.key,
                        subj.system,
                        subj.code,
                        subj.label,
                    )

            for tid_raw in card.get("holds_on") or ():
                tid = str(tid_raw).strip()
                if tid:
                    pk = (rid, snap, tid, snap, "holds_on")
                    claim_term_rows_by_pk[pk] = pk
            for tid_raw in card.get("defines_terms") or ():
                tid = str(tid_raw).strip()
                if tid:
                    pk = (rid, snap, tid, snap, "defines_term")
                    claim_term_rows_by_pk[pk] = pk

            for st in card.get("inference_steps") or ():
                step_id = str(st["step_id"])
                st_ver = str(st.get("conclusion_version") or snap)
                if st_ver != snap:
                    return Err(
                        Refusal(
                            AtlasErrorCode.SNAPSHOT_REVISION_MISMATCH,
                            f"Inference step {step_id} conclusion_version={st_ver!r} != {snap!r}",
                        )
                    )
                step_pk = (step_id, st_ver)
                step_rows_by_pk[step_pk] = (
                    step_id,
                    str(st["conclusion_id"]),
                    st_ver,
                    str(st["method"]),
                    str(st.get("grouping_origin") or "structural_dag_inferred"),
                    [str(x) for x in (st.get("applicable_terms") or ())],
                    str(st.get("verification_type") or ""),
                    st.get("evidence_receipt"),
                    st.get("notes"),
                )
                for pr in st.get("jointly_required_premises") or ():
                    pr_id = str(pr["premise_id"])
                    pr_ver = str(pr.get("premise_version") or snap)
                    if pr_ver != snap or pr_id not in valid_claim_ids:
                        skipped_dangling_premises += 1
                        continue
                    pr_pk = (step_id, st_ver, pr_id, pr_ver, str(pr["edge_kind"]))
                    premise_rows_by_pk[pr_pk] = (
                        step_id,
                        st_ver,
                        pr_id,
                        pr_ver,
                        str(pr["edge_kind"]),
                        bool(pr.get("is_jointly_required", True)),
                        str(pr.get("note") or ""),
                    )

            for ml in card.get("motivation_links") or ():
                from_id = str(ml["from_id"])
                to_id = str(ml["to_id"])
                from_ver = str(ml.get("from_version") or snap)
                to_ver = str(ml.get("to_version") or snap)
                if from_ver != snap or to_ver != snap or from_id not in valid_claim_ids or to_id not in valid_claim_ids:
                    skipped_dangling_motivations += 1
                    continue
                ml_kind = str(ml.get("kind") or "motivates_bridge")
                ml_pk = (from_id, from_ver, to_id, to_ver, ml_kind)
                motivation_rows_by_pk[ml_pk] = (
                    from_id,
                    from_ver,
                    to_id,
                    to_ver,
                    ml_kind,
                    str(ml.get("note") or ""),
                )

            lean_file = card.get("lean_file")
            if lean_file:
                ev_id = f"{rid}:lean_proof"
                theorems = [str(x) for x in (card.get("lean_theorems") or ())]
                evidence_rows_by_pk[(ev_id, snap)] = (
                    ev_id,
                    rid,
                    snap,
                    str(lean_file),
                    None,
                    ", ".join(theorems)[:500] if theorems else card.get("lean_module"),
                    None,
                    None,
                    "lean_proof",
                    "formally_checked" if (card.get("evidence_state") or {}).get("lean_receipt_verified") else "reported_by_source",
                )
            lean_receipt = card.get("lean_receipt")
            if lean_receipt:
                ev_id = f"{rid}:lean_receipt"
                evidence_rows_by_pk[(ev_id, snap)] = (
                    ev_id,
                    rid,
                    snap,
                    str(lean_receipt),
                    None,
                    card.get("lean_module"),
                    None,
                    None,
                    "lean_receipt",
                    "formally_checked" if (card.get("evidence_state") or {}).get("lean_receipt_verified") else "reported_by_source",
                )
            for idx, rpath in enumerate(card.get("rust_checks") or ()):
                ev_id = f"{rid}:rust_check:{idx}"
                evidence_rows_by_pk[(ev_id, snap)] = (
                    ev_id,
                    rid,
                    snap,
                    str(rpath),
                    None,
                    None,
                    None,
                    None,
                    "rust_check",
                    "numerically_tested" if (card.get("evidence_state") or {}).get("rust_current_receipt") else "rust_check_registered",
                )
            for idx, dref in enumerate(card.get("doc_refs") or ()):
                ev_id = f"{rid}:doc_ref:{idx}"
                evidence_rows_by_pk[(ev_id, snap)] = (
                    ev_id,
                    rid,
                    snap,
                    str(dref),
                    None,
                    None,
                    None,
                    None,
                    "derivation_prose",
                    "reported_by_source",
                )

        chunk_rows: list[tuple[Any, ...]] = []
        for ck in chunks or ():
            line_span = ck.get("line_span") or [1, 1]
            chunk_rows.append(
                (
                    str(ck["chunk_id"]),
                    snap,
                    str(ck["parent_section_id"]),
                    str(ck["doc_id"]),
                    int(ck["chunk_ordinal"]),
                    int(ck["total_chunks_in_section"]),
                    bool(ck.get("is_continuation", False)),
                    ck.get("continuation_of_chunk"),
                    str(ck["source_path"]),
                    str(ck["source_blob_sha256"]),
                    str(ck["source_category"]),
                    str(ck["role"]),
                    str(ck["edition"]),
                    str(ck["section_status"]),
                    int(line_span[0]),
                    int(line_span[1]),
                    [str(x) for x in (ck.get("asserted_claims") or ())],
                    [str(x) for x in (ck.get("mentioned_claims") or ())],
                    [str(x) for x in (ck.get("holds_on") or ())],
                    int(ck["word_count"]),
                    str(ck.get("embedding_model_version") or "none_lexical_only"),
                    str(ck["embedding_text_sha256"]),
                    str(ck["record_sha256"]),
                    str(ck.get("raw_body") or ""),
                    str(ck["text"]),
                    None,
                )
            )

        try:
            import psycopg
        except ImportError as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"psycopg is required for PostgreSQL sync: {exc}"))
        try:
            with self._connect(autocommit=False) as conn:
                with conn.transaction():
                    conn.execute("SET LOCAL statement_timeout = '0'")
                    conn.execute("DELETE FROM omega_memory.snapshots WHERE snapshot_revision = %s", (snap,))
                    conn.execute(
                        """
                        INSERT INTO omega_memory.snapshots (
                            snapshot_revision, declared_input_scope, total_cards, total_sections, total_chunks, is_published
                        ) VALUES (%s, %s, %s, %s, %s, TRUE)
                        """,
                        (
                            snap,
                            summary.declared_input_scope,
                            summary.total_result_cards,
                            summary.total_exported_sections,
                            len(chunk_rows),
                        ),
                    )
                    with conn.cursor() as cur:
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.term_versions (
                                term_id, term_version, defining_claim_id, title, definition_statement, scope_notes, content_sha256
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s)
                            """,
                            list(term_rows_by_id.values()),
                        )
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.claim_versions (
                                claim_id, claim_version, code, title, layer, bucket, status_detail, effective_status,
                                tripartite_classification, human_reviewed, human_review_record, verification_types,
                                evidence_state, statement, holds_on, defines_terms, discharged_by, lean_module,
                                lean_file, lean_theorems, lean_receipt, rust_checks, doc_refs, receipt_binding_scope,
                                counterexamples, primary_subject_key, primary_subject_code, claim_role, descriptive_slug,
                                subject_taxonomy, content_sha256, embedding
                            ) VALUES (
                                %s, %s, %s, %s, %s, %s, %s, %s,
                                %s, %s, %s::jsonb, %s,
                                %s::jsonb, %s, %s, %s, %s, %s,
                                %s, %s, %s, %s, %s, %s,
                                %s, %s, %s, %s, %s,
                                %s::jsonb, %s, %s::vector
                            )
                            """,
                            claim_rows,
                            batch_size=250,
                        )
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.claim_subjects (
                                claim_id, claim_version, subject_role, subject_key, subject_system, subject_code, subject_label
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s)
                            """,
                            list(subject_rows_by_pk.values()),
                        )
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.claim_version_terms (
                                claim_id, claim_version, term_id, term_version, term_role
                            ) VALUES (%s, %s, %s, %s, %s)
                            """,
                            list(claim_term_rows_by_pk.values()),
                        )
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.inference_steps (
                                step_id, conclusion_claim_id, conclusion_version, method, grouping_origin,
                                applicable_terms, verification_type, evidence_receipt_path, notes
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
                            """,
                            list(step_rows_by_pk.values()),
                        )
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.step_premises (
                                step_id, conclusion_version, premise_claim_id, premise_version,
                                edge_kind, is_jointly_required, premise_note
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s)
                            """,
                            list(premise_rows_by_pk.values()),
                        )
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.motivation_links (
                                from_claim_id, from_version, to_claim_id, to_version, link_kind, note
                            ) VALUES (%s, %s, %s, %s, %s, %s)
                            """,
                            list(motivation_rows_by_pk.values()),
                        )
                        _batch_insert(
                            cur,
                            """
                            INSERT INTO omega_memory.evidence_links (
                                evidence_id, claim_id, claim_version, source_path, source_blob_sha256,
                                symbol_or_section, line_start, line_end, evidence_role, verification_type
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                            """,
                            list(evidence_rows_by_pk.values()),
                        )
                        if chunk_rows:
                            _batch_insert(
                                cur,
                                """
                                INSERT INTO omega_memory.retrieval_chunks (
                                    chunk_id, snapshot_revision, parent_section_id, doc_id, chunk_ordinal,
                                    total_chunks_in_section, is_continuation, continuation_of_chunk, source_path,
                                    source_blob_sha256, source_category, role, edition, section_status,
                                    line_start, line_end, asserted_claims, mentioned_claims, holds_on,
                                    word_count, embedding_model_version, embedding_text_sha256, record_sha256,
                                    raw_body, text, embedding
                                ) VALUES (
                                    %s, %s, %s, %s, %s,
                                    %s, %s, %s, %s,
                                    %s, %s, %s, %s, %s,
                                    %s, %s, %s, %s, %s,
                                    %s, %s, %s, %s,
                                    %s, %s, %s::vector
                                )
                                """,
                                chunk_rows,
                                batch_size=250,
                            )

                db_bytes = int(conn.execute("SELECT pg_database_size(current_database())").fetchone()[0])
                schema_bytes = int(
                    conn.execute(
                        """
                        SELECT COALESCE(SUM(pg_total_relation_size(c.oid)), 0)
                          FROM pg_class c
                          JOIN pg_namespace n ON n.oid = c.relnamespace
                         WHERE n.nspname = 'omega_memory' AND c.relkind IN ('r', 't', 'i', 'm')
                        """
                    ).fetchone()[0]
                )

            return Ok(
                {
                    "status": "OK",
                    "counts": {
                        "snapshots": 1,
                        "term_versions": len(term_rows_by_id),
                        "claim_versions": len(claim_rows),
                        "claim_subjects": len(subject_rows_by_pk),
                        "claim_version_terms": len(claim_term_rows_by_pk),
                        "inference_steps": len(step_rows_by_pk),
                        "step_premises": len(premise_rows_by_pk),
                        "motivation_links": len(motivation_rows_by_pk),
                        "evidence_links": len(evidence_rows_by_pk),
                        "retrieval_chunks": len(chunk_rows),
                    },
                    "skipped_dangling_premises": skipped_dangling_premises,
                    "skipped_dangling_motivations": skipped_dangling_motivations,
                    "pg_database_size_bytes": db_bytes,
                    "pg_database_size_mb": round(db_bytes / (1024 * 1024), 2),
                    "omega_memory_schema_bytes": schema_bytes,
                    "omega_memory_schema_mb": round(schema_bytes / (1024 * 1024), 2),
                }
            )
        except (psycopg.Error, OSError, ValueError, TypeError) as exc:
            return Err(
                Refusal(
                    AtlasErrorCode.STORAGE_ERROR,
                    f"PostgreSQL sync failed: {exc}",
                )
            )

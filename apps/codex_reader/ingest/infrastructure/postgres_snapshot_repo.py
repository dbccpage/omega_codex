"""PostgreSQL SnapshotRepositoryPort adapter using parameterized psycopg3 queries."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from ..domain.entities import SnapshotBundle
from ..domain.errors import ErrorCode, ReaderIngestError
from ..domain.result import Err, Ok, Result


class PostgresSnapshotRepository:
    """Writes one complete snapshot transactionally and atomically flips is_published."""

    def __init__(
        self,
        database_url: str,
        retain_snapshots: int = 2,
        sslrootcert: Path | None = None,
    ) -> None:
        self._database_url = database_url
        self._retain_snapshots = max(1, retain_snapshots)
        self._sslrootcert = sslrootcert

    def _connect_kwargs(self) -> dict[str, Any]:
        kwargs: dict[str, Any] = {}
        if self._sslrootcert and self._sslrootcert.is_file():
            if "sslrootcert=" not in self._database_url:
                kwargs["sslrootcert"] = str(self._sslrootcert)
            if "sslmode=" not in self._database_url:
                kwargs["sslmode"] = "verify-full"
        return kwargs

    def apply_migrations(self, migrations_dir: Path) -> Result[list[str], ReaderIngestError]:
        """Apply numbered SQL migration files idempotently in sorted order."""
        try:
            import psycopg
        except ImportError as exc:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.PERSISTENCE_FAILURE,
                    message=f"psycopg is required for Postgres migrations: {exc}",
                )
            )
        sql_files = sorted(migrations_dir.glob("*.sql"))
        if not sql_files:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.MALFORMED_SOURCE_DATA,
                    message=f"No .sql migration files found in {migrations_dir}",
                )
            )
        applied: list[str] = []
        try:
            with psycopg.connect(self._database_url, **self._connect_kwargs()) as conn:
                with conn.cursor() as cur:
                    for sql_path in sql_files:
                        cur.execute(sql_path.read_text(encoding="utf-8"))
                        applied.append(sql_path.name)
                conn.commit()
            return Ok(applied)
        except Exception as exc:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.PERSISTENCE_FAILURE,
                    message=f"Postgres migration failed: {exc}",
                )
            )

    def publish_snapshot(
        self, bundle: SnapshotBundle
    ) -> Result[int, ReaderIngestError]:
        try:
            import psycopg
        except ImportError as exc:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.PERSISTENCE_FAILURE,
                    message=f"psycopg is required for Postgres publishing: {exc}",
                )
            )

        try:
            with psycopg.connect(self._database_url, **self._connect_kwargs()) as conn:
                with conn.cursor() as cur:
                    snapshot_id = self._insert_in_cursor(cur, bundle)
                conn.commit()
            return Ok(snapshot_id)
        except Exception as exc:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.PERSISTENCE_FAILURE,
                    message=f"Postgres snapshot publish failed: {exc}",
                )
            )

    def _insert_in_cursor(self, cur: Any, bundle: SnapshotBundle) -> int:
        uploaded_cnt = sum(1 for b in bundle.blobs if not b.body_omitted)
        omitted_cnt = sum(1 for b in bundle.blobs if b.body_omitted)

        cur.execute(
            "DELETE FROM codex_reader.snapshots WHERE git_revision = %s",
            (bundle.revision.sha,),
        )
        cur.execute(
            """
            INSERT INTO codex_reader.snapshots (
                git_revision, claim_map_revision, preferred_path_rule, is_published,
                node_count, edge_count, file_count, blob_uploaded_count, blob_omitted_count
            )
            VALUES (%s, %s, %s, FALSE, %s, %s, %s, %s, %s)
            RETURNING snapshot_id
            """,
            (
                bundle.revision.sha,
                bundle.claim_map_revision,
                bundle.preferred_path_rule,
                len(bundle.claims),
                len(bundle.edges),
                len(bundle.files),
                uploaded_cnt,
                omitted_cnt,
            ),
        )
        row = cur.fetchone()
        snapshot_id = int(row[0])

        cur.executemany(
            """
            INSERT INTO codex_reader.terms (snapshot_id, term_name, supplier_claim_id)
            VALUES (%s, %s, %s)
            """,
            [(snapshot_id, t.term_name, t.supplier_claim_id) for t in bundle.terms],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.claims (
                snapshot_id, id, code, title, statement, bucket, status_detail,
                status_category, is_open_obligation, layer, place,
                holds_on, defines_terms, statement_sha256, metadata
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s::jsonb)
            """,
            [
                (
                    snapshot_id,
                    c.id,
                    c.code,
                    c.title,
                    c.statement,
                    c.bucket,
                    c.status_detail,
                    c.status_category.value,
                    c.is_open_obligation,
                    c.layer,
                    c.place,
                    list(c.holds_on),
                    list(c.defines_terms),
                    c.statement_sha256,
                    json.dumps(c.metadata, ensure_ascii=False),
                )
                for c in bundle.claims
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.edges (
                snapshot_id, edge_ordinal, from_id, to_id, kind, is_deductive, note
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    e.ordinal,
                    e.from_id,
                    e.to_id,
                    e.kind,
                    e.is_deductive,
                    e.note,
                )
                for e in bundle.edges
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.evidence (
                snapshot_id, evidence_ordinal, claim_id, role, raw_ref,
                resolved_path, fragment, symbol, annotation, path_exists
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    ev.ordinal,
                    ev.claim_id,
                    ev.role,
                    ev.raw_ref,
                    ev.resolved_path,
                    ev.fragment,
                    ev.symbol,
                    ev.annotation,
                    ev.path_exists,
                )
                for ev in bundle.evidence
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.blobs (
                git_blob, byte_size, content_type, storage_key,
                body_omitted, head_excerpt, head_excerpt_lines
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s)
            ON CONFLICT (git_blob) DO UPDATE SET
                storage_key = EXCLUDED.storage_key,
                body_omitted = EXCLUDED.body_omitted,
                head_excerpt = COALESCE(EXCLUDED.head_excerpt, codex_reader.blobs.head_excerpt),
                head_excerpt_lines = GREATEST(EXCLUDED.head_excerpt_lines, codex_reader.blobs.head_excerpt_lines)
            """,
            [
                (
                    b.git_blob,
                    b.byte_size,
                    b.content_type,
                    b.storage_key,
                    b.body_omitted,
                    b.head_excerpt,
                    b.head_excerpt_lines,
                )
                for b in bundle.blobs
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.files (
                snapshot_id, path, git_mode, git_blob, bytes, topic, kind,
                preferred_path, same_blob_paths, owner_ids, previous_paths
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    f.path,
                    f.git_mode,
                    f.git_blob,
                    f.bytes,
                    f.topic,
                    f.kind,
                    f.preferred_path,
                    f.same_blob_paths,
                    list(f.owner_ids),
                    list(f.previous_paths),
                )
                for f in bundle.files
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.rungs (
                snapshot_id, rung_key, rung_order, name, about, exit_test,
                status, forced_summary, admitted_summary, missing_summary
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    r.rung_key,
                    r.rung_order,
                    r.name,
                    r.about,
                    r.exit_test,
                    r.status,
                    r.forced_summary,
                    r.admitted_summary,
                    r.missing_summary,
                )
                for r in bundle.rungs
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.reading_steps (
                snapshot_id, rung, step_in_rung, dag_id, caption,
                price_or_result_on_terms, rung_section,
                open_obligations_in_closure, input_closure_dag_ids,
                priced_intermediate_steps, direct_terms_and_suppliers,
                inherited_terms_and_suppliers, ledger_gap, remaining_obligation
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s::jsonb, %s::jsonb, %s::jsonb, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    s.rung,
                    s.step_in_rung,
                    s.dag_id,
                    s.caption,
                    s.price_or_result_on_terms,
                    s.rung_section,
                    list(s.open_obligations_in_closure),
                    list(s.input_closure_dag_ids),
                    json.dumps(list(s.priced_intermediate_steps), ensure_ascii=False),
                    json.dumps(
                        [list(p) for p in s.direct_terms_and_suppliers],
                        ensure_ascii=False,
                    ),
                    json.dumps(
                        [list(p) for p in s.inherited_terms_and_suppliers],
                        ensure_ascii=False,
                    ),
                    s.ledger_gap,
                    s.remaining_obligation,
                )
                for s in bundle.reading_steps
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.rung_micro_steps (
                snapshot_id, rung, row_ordinal, section, dag_id,
                step_in_record, step_label, price, direct_terms, dag_status
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    m.rung,
                    m.row_ordinal,
                    m.section,
                    m.dag_id,
                    m.step_in_record,
                    m.step_label,
                    m.price,
                    m.direct_terms,
                    m.dag_status,
                )
                for m in bundle.rung_micro_steps
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.open_obligations (
                snapshot_id, dag_id, place, place_group, dag_status,
                status_category, title, statement, source_documents, local_followup
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    o.dag_id,
                    o.place,
                    o.place_group.value,
                    o.dag_status,
                    o.status_category.value,
                    o.title,
                    o.statement,
                    list(o.source_documents),
                    o.local_followup,
                )
                for o in bundle.open_obligations
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.claim_map_links (
                snapshot_id, link_ordinal, dag_id, ledger_claim_id,
                link_strength, ledger_status, ledger_lines,
                has_atlas_prose, atlas_prose_lines
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    c.ordinal,
                    c.dag_id,
                    c.ledger_claim_id,
                    c.link_strength,
                    c.ledger_status,
                    c.ledger_lines,
                    c.has_atlas_prose,
                    list(c.atlas_prose_lines),
                )
                for c in bundle.claim_map_links
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.atlas_passages (snapshot_id, source_line, heading, body)
            VALUES (%s, %s, %s, %s)
            """,
            [
                (snapshot_id, p.source_line, p.heading, p.body)
                for p in bundle.atlas_passages
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.atlas_sections (
                snapshot_id, section_ordinal, level, anchor, heading,
                line_start, line_end, body, referenced_ids
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    sec.ordinal,
                    sec.level,
                    sec.anchor,
                    sec.heading,
                    sec.line_start,
                    sec.line_end,
                    sec.body,
                    list(sec.referenced_ids),
                )
                for sec in bundle.atlas_sections
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.changelog_entries (
                snapshot_id, entry_ordinal, heading, line_start, body, referenced_ids
            )
            VALUES (%s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    ch.ordinal,
                    ch.heading,
                    ch.line_start,
                    ch.body,
                    list(ch.referenced_ids),
                )
                for ch in bundle.changelog_entries
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.provenance_entries (
                snapshot_id, entry_ordinal, current_path, source_path,
                sha256, size_bytes, edited_after_copy, category
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    pr.ordinal,
                    pr.current_path,
                    pr.source_path,
                    pr.sha256,
                    pr.size_bytes,
                    pr.edited_after_copy,
                    pr.category,
                )
                for pr in bundle.provenance_entries
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.tfqm_records (
                snapshot_id, record_ordinal, source_revision, record_type,
                record_id, stage, status, joint_inputs, output_id, summary
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    tr.ordinal,
                    tr.source_revision,
                    tr.record_type,
                    tr.record_id,
                    tr.stage,
                    tr.status,
                    list(tr.joint_inputs),
                    tr.output_id,
                    tr.summary,
                )
                for tr in bundle.tfqm_records
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.wall_assets (
                snapshot_id, asset_key, title, rung, media_type, byte_size, storage_key
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s)
            """,
            [
                (
                    snapshot_id,
                    w.asset_key,
                    w.title,
                    w.rung,
                    w.media_type,
                    w.byte_size,
                    w.storage_key,
                )
                for w in bundle.wall_assets
            ],
        )

        cur.executemany(
            """
            INSERT INTO codex_reader.corpus_docs (snapshot_id, doc_key, body)
            VALUES (%s, %s, %s)
            """,
            [
                (snapshot_id, "tfqm_migration", bundle.tfqm_migration_markdown),
                (snapshot_id, "atlas_readme", bundle.atlas_readme_markdown),
            ],
        )

        # Atomically flip published pointer inside the same transaction
        cur.execute(
            "UPDATE codex_reader.snapshots SET is_published = FALSE WHERE is_published = TRUE"
        )
        cur.execute(
            "UPDATE codex_reader.snapshots SET is_published = TRUE WHERE snapshot_id = %s",
            (snapshot_id,),
        )

        # Enforce bounded snapshot retention (default 2) for 500 MB free-tier safety
        cur.execute(
            """
            DELETE FROM codex_reader.snapshots
            WHERE snapshot_id NOT IN (
                SELECT snapshot_id
                FROM codex_reader.snapshots
                ORDER BY is_published DESC, snapshot_id DESC
                LIMIT %s
            )
            """,
            (self._retain_snapshots,),
        )
        return snapshot_id

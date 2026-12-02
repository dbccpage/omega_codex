"""PostgreSQL bulk COPY + set-based SCD Type 2 diff repository for full corpus ingest."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import re

import psycopg
from psycopg import sql
from sqlalchemy import Connection, Engine, text
from sqlalchemy.exc import SQLAlchemyError
from sqlalchemy.orm import Session, sessionmaker

from apps.codex_studio.backend.domain.models import (
    CorpusParitySummary,
    CorpusSnapshot,
    IngestReceipt,
)
from apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
)


_SQL_IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_SQL_COLUMN = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*) (TEXT|INTEGER|BIGINT) NOT NULL$")


def _sql_ident(name: str) -> sql.Identifier:
    """Return a quoted PostgreSQL identifier, or refuse the name."""
    if not isinstance(name, str) or _SQL_IDENT.fullmatch(name) is None:
        raise ValueError(f"refusing SQL identifier: {name!r}")
    return sql.Identifier(name)


def _sql_columns_ddl(columns_ddl: str) -> sql.Composed:
    """Rebuild a temp-table column list from identifier and type allowlists."""
    rebuilt: list[sql.Composable] = []
    for part in columns_ddl.split(","):
        match = _SQL_COLUMN.fullmatch(part.strip())
        if match is None:
            raise ValueError(f"refusing SQL column declaration: {part!r}")
        rebuilt.append(
            sql.SQL("{} {} NOT NULL").format(sql.Identifier(match.group(1)), sql.SQL(match.group(2)))
        )
    if not rebuilt:
        raise ValueError("refusing empty SQL column list")
    return sql.SQL(", ").join(rebuilt)


def _qualified_column_pairs(columns: Sequence[str]) -> sql.Composed:
    return sql.SQL(" AND ").join(
        sql.SQL("tgt.{} = src.{}").format(_sql_ident(column), _sql_ident(column)) for column in columns
    )


@dataclass(frozen=True, slots=True)
class _RelvarSyncSpec:
    """Declarative specification for synchronizing one 6NF temporal relvar."""

    table_name: str
    temp_name: str
    key_columns: tuple[str, ...]
    value_columns: tuple[str, ...]


def _load_temp_table(
    raw_cur: psycopg.Cursor,
    temp_name: str,
    columns_ddl: str,
    column_names: tuple[str, ...],
    rows: Sequence[tuple[object, ...]],
) -> None:
    temp_sql = _sql_ident(temp_name)
    column_sql = sql.SQL(", ").join(_sql_ident(name) for name in column_names)
    raw_cur.execute(
        sql.SQL("CREATE TEMP TABLE {} ({}) ON COMMIT DROP").format(temp_sql, _sql_columns_ddl(columns_ddl))
    )
    if not rows:
        return
    with raw_cur.copy(sql.SQL("COPY {} ({}) FROM STDIN").format(temp_sql, column_sql)) as copy:
        for row in rows:
            copy.write_row(row)


def _sync_temporal_relvar(
    sa_conn: Connection,
    spec: _RelvarSyncSpec,
    rev_seq: int,
    ts_iso: str,
) -> tuple[int, int]:
    raw_conn = sa_conn.connection.dbapi_connection
    if raw_conn is None:
        raise RuntimeError("No DBAPI connection available for relvar sync")
    with raw_conn.cursor() as raw_cur:
        return _sync_temporal_relvar_on_cursor(raw_cur, spec, rev_seq, ts_iso)


def _sync_temporal_relvar_on_cursor(
    raw_cur: psycopg.Cursor,
    spec: _RelvarSyncSpec,
    rev_seq: int,
    ts_iso: str,
) -> tuple[int, int]:
    table_sql = _sql_ident(spec.table_name)
    temp_sql = _sql_ident(spec.temp_name)
    all_names = spec.key_columns + spec.value_columns
    key_join = _qualified_column_pairs(spec.key_columns)
    row_join = _qualified_column_pairs(all_names)
    src_select = sql.SQL(", ").join(sql.SQL("src.{}").format(_sql_ident(column)) for column in all_names)
    all_col_list = sql.SQL(", ").join(_sql_ident(column) for column in all_names)

    raw_cur.execute(
        sql.SQL(
            """
            UPDATE codex_studio.{} AS tgt
            SET valid_during = tstzrange(lower(tgt.valid_during), CAST(%s AS TIMESTAMPTZ), '[)')
            WHERE tgt.is_current
              AND NOT EXISTS (
                  SELECT 1 FROM {} AS src
                  WHERE {}
              )
            """
        ).format(table_sql, temp_sql, row_join),
        (ts_iso,),
    )
    rows_closed = int(raw_cur.rowcount or 0)

    raw_cur.execute(
        sql.SQL(
            """
            INSERT INTO codex_studio.{} ({}, rev_seq, valid_during)
            SELECT {}, %s, tstzrange(CAST(%s AS TIMESTAMPTZ), 'infinity', '[)')
            FROM {} AS src
            WHERE NOT EXISTS (
                SELECT 1 FROM codex_studio.{} AS tgt
                WHERE tgt.is_current AND {}
            )
            """
        ).format(table_sql, all_col_list, src_select, temp_sql, table_sql, key_join),
        (rev_seq, ts_iso),
    )
    rows_inserted = int(raw_cur.rowcount or 0)
    return rows_inserted, rows_closed


@dataclass(frozen=True, slots=True)
class PostgresCorpusIngestRepository:
    """Set-based SCD Type 2 ingest adapter implementing CorpusIngestRepositoryPort."""

    engine: Engine
    session_factory: sessionmaker[Session]

    def ingest_snapshot(
        self, snapshot: CorpusSnapshot, recorded_at_iso: str
    ) -> Result[IngestReceipt, Refusal]:
        """Own a transaction for bulk COPY and the SCD Type 2 diff."""
        try:
            with self.engine.begin() as sa_conn:
                result = self.ingest_snapshot_on_connection(sa_conn, snapshot, recorded_at_iso)
                if isinstance(result, Err):
                    sa_conn.rollback()
                return result
        except (SQLAlchemyError, psycopg.Error) as exc:
            return Err(
                Refusal(
                    StudioErrorCode.PERSISTENCE_ERROR,
                    f"Corpus ingest transaction failed: {exc}",
                    subject=snapshot.snapshot_sha256.value,
                )
            )

    def ingest_snapshot_on_connection(
        self, sa_conn: Connection, snapshot: CorpusSnapshot, recorded_at_iso: str
    ) -> Result[IngestReceipt, Refusal]:
        """Join the caller's transaction without committing or closing its connection.

        Call before other statements so the READ COMMITTED setup applies. The
        caller must raise or roll back on Err to abort its complete publication.
        """
        try:
            # A waiting writer must see the preceding commit on its first tip read.
            sa_conn.execute(text("SET TRANSACTION ISOLATION LEVEL READ COMMITTED"))
            sa_conn.execute(text("SELECT pg_advisory_xact_lock(712438201, 1)"))
            latest_row = sa_conn.execute(
                text(
                    """
                    SELECT rev_seq, rev_sha256,
                           recorded_at >= CAST(:ts AS TIMESTAMPTZ) AS non_monotonic
                    FROM codex_studio.snapshot_rev
                    ORDER BY rev_seq DESC LIMIT 1
                    """
                ),
                {"ts": recorded_at_iso},
            ).one_or_none()

            if latest_row is not None and latest_row.rev_sha256 == snapshot.snapshot_sha256.value:
                return Ok(
                    IngestReceipt(
                        rev_seq=int(latest_row.rev_seq),
                        snapshot_sha256=snapshot.snapshot_sha256,
                        reused_existing_rev=True,
                        node_count=len(snapshot.nodes),
                        edge_count=len(snapshot.edges),
                        term_count=len(snapshot.terms),
                        atlas_file_count=len(snapshot.atlas_documents),
                        rows_inserted=0,
                        rows_closed=0,
                    )
                )

            if latest_row is not None and latest_row.non_monotonic:
                return Err(
                    Refusal(
                        StudioErrorCode.PERSISTENCE_ERROR,
                        "recorded_at_iso must be strictly greater than previous snapshot_rev.recorded_at",
                        subject=recorded_at_iso,
                    )
                )

            raw_conn = sa_conn.connection.dbapi_connection
            if raw_conn is None:
                return Err(
                    Refusal(
                        StudioErrorCode.PERSISTENCE_ERROR,
                        "No DBAPI connection available for COPY staging",
                        subject=snapshot.snapshot_sha256.value,
                    )
                )

            parent_rev_seq = int(latest_row.rev_seq) if latest_row is not None else 0
            rev_seq = int(
                sa_conn.execute(
                    text(
                        """
                        INSERT INTO codex_studio.snapshot_rev (rev_sha256, parent_rev_seq, recorded_at)
                        VALUES (:sha, :parent_rev, CAST(:ts AS TIMESTAMPTZ))
                        RETURNING rev_seq
                        """
                    ),
                    {
                        "sha": snapshot.snapshot_sha256.value,
                        "parent_rev": parent_rev_seq,
                        "ts": recorded_at_iso,
                    },
                ).scalar_one()
            )

            with raw_conn.cursor() as raw_cur:
                _load_temp_table(
                    raw_cur,
                    "tmp_dag_node",
                    "dag_id TEXT NOT NULL",
                    ("dag_id",),
                    [(n.dag_id,) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_term",
                    "term_id TEXT NOT NULL, defining_dag_id TEXT NOT NULL",
                    ("term_id", "defining_dag_id"),
                    [(t.term_id, t.defining_dag_id) for t in snapshot.terms],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_stage",
                    "dag_id TEXT NOT NULL, stage_key TEXT NOT NULL",
                    ("dag_id", "stage_key"),
                    [(n.dag_id, n.stage_key.value) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_statement",
                    "dag_id TEXT NOT NULL, statement TEXT NOT NULL",
                    ("dag_id", "statement"),
                    [(n.dag_id, n.statement) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_bucket",
                    "dag_id TEXT NOT NULL, bucket_code TEXT NOT NULL",
                    ("dag_id", "bucket_code"),
                    [(n.dag_id, n.bucket_code.value) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_readiness",
                    "dag_id TEXT NOT NULL, readiness_color TEXT NOT NULL, rationale TEXT NOT NULL",
                    ("dag_id", "readiness_color", "rationale"),
                    [(n.dag_id, n.readiness_color.value, n.rationale) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_title",
                    "dag_id TEXT NOT NULL, title TEXT NOT NULL",
                    ("dag_id", "title"),
                    [(n.dag_id, n.title) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_code",
                    "dag_id TEXT NOT NULL, node_code TEXT NOT NULL",
                    ("dag_id", "node_code"),
                    [(n.dag_id, n.node_code) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_source_layer",
                    "dag_id TEXT NOT NULL, source_layer TEXT NOT NULL",
                    ("dag_id", "source_layer"),
                    [(n.dag_id, n.source_layer) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_status_detail",
                    "dag_id TEXT NOT NULL, status_detail TEXT NOT NULL",
                    ("dag_id", "status_detail"),
                    [(n.dag_id, n.status_detail.value) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_source_bucket",
                    "dag_id TEXT NOT NULL, source_bucket TEXT NOT NULL",
                    ("dag_id", "source_bucket"),
                    [(n.dag_id, n.source_bucket.value) for n in snapshot.nodes],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_dag_edge",
                    "parent_dag_id TEXT NOT NULL, child_dag_id TEXT NOT NULL, edge_kind TEXT NOT NULL",
                    ("parent_dag_id", "child_dag_id", "edge_kind"),
                    [(e.parent_dag_id, e.child_dag_id, e.edge_kind.value) for e in snapshot.edges],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_term_link",
                    "dag_id TEXT NOT NULL, term_id TEXT NOT NULL, role_kind TEXT NOT NULL",
                    ("dag_id", "term_id", "role_kind"),
                    [(tl.dag_id, tl.term_id, tl.role_kind) for tl in snapshot.term_links],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_node_obligation",
                    (
                        "obligation_id TEXT NOT NULL, dag_id TEXT NOT NULL, "
                        "deficit_kind TEXT NOT NULL, blocking_reason TEXT NOT NULL, priority_rank INTEGER NOT NULL"
                    ),
                    ("obligation_id", "dag_id", "deficit_kind", "blocking_reason", "priority_rank"),
                    [
                        (o.obligation_id, o.dag_id, o.deficit_kind, o.blocking_reason, o.priority_rank)
                        for o in snapshot.obligations
                    ],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_proof_anchor",
                    (
                        "anchor_id TEXT NOT NULL, dag_id TEXT NOT NULL, "
                        "anchor_kind TEXT NOT NULL, target_ref TEXT NOT NULL, locator_sha256 TEXT NOT NULL"
                    ),
                    ("anchor_id", "dag_id", "anchor_kind", "target_ref", "locator_sha256"),
                    [
                        (a.anchor_id, a.dag_id, a.anchor_kind, a.target_ref, a.locator_sha256.value)
                        for a in snapshot.proof_anchors
                    ],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_artifact",
                    (
                        "artifact_id TEXT NOT NULL, dag_id TEXT NOT NULL, artifact_kind TEXT NOT NULL, "
                        "content_sha256 TEXT NOT NULL, closure_sha256 TEXT NOT NULL, toolchain_sha256 TEXT NOT NULL"
                    ),
                    (
                        "artifact_id",
                        "dag_id",
                        "artifact_kind",
                        "content_sha256",
                        "closure_sha256",
                        "toolchain_sha256",
                    ),
                    [
                        (
                            ar.artifact_id,
                            ar.dag_id,
                            ar.artifact_kind,
                            ar.content_sha256.value,
                            ar.closure_sha256.value,
                            ar.toolchain_sha256.value,
                        )
                        for ar in snapshot.artifacts
                    ],
                )
                _load_temp_table(
                    raw_cur,
                    "tmp_atlas_document",
                    (
                        "rel_path TEXT NOT NULL, media_kind TEXT NOT NULL, "
                        "byte_size BIGINT NOT NULL, content_sha256 TEXT NOT NULL"
                    ),
                    ("rel_path", "media_kind", "byte_size", "content_sha256"),
                    [
                        (doc.rel_path, doc.media_kind, doc.byte_size, doc.content_sha256.value)
                        for doc in snapshot.atlas_documents
                    ],
                )

            total_inserted = 0
            total_closed = 0

            node_ins = sa_conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.dag_node (dag_id, created_at)
                    SELECT dag_id, CAST(:ts AS TIMESTAMPTZ) FROM tmp_dag_node
                    ON CONFLICT (dag_id) DO NOTHING
                    """
                ),
                {"ts": recorded_at_iso},
            )
            total_inserted += int(node_ins.rowcount or 0)

            term_ins = sa_conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.term (term_id, statement, source_rev_seq, created_at)
                    SELECT term_id, term_id, :rev_seq, CAST(:ts AS TIMESTAMPTZ) FROM tmp_term
                    ON CONFLICT (term_id) DO NOTHING
                    """
                ),
                {"rev_seq": rev_seq, "ts": recorded_at_iso},
            )
            total_inserted += int(term_ins.rowcount or 0)

            specs = (
                _RelvarSyncSpec("node_presence", "tmp_dag_node", ("dag_id",), ()),
                _RelvarSyncSpec("term_definer", "tmp_term", ("term_id",), ("defining_dag_id",)),
                _RelvarSyncSpec("node_stage", "tmp_node_stage", ("dag_id",), ("stage_key",)),
                _RelvarSyncSpec("node_statement", "tmp_node_statement", ("dag_id",), ("statement",)),
                _RelvarSyncSpec("node_bucket", "tmp_node_bucket", ("dag_id",), ("bucket_code",)),
                _RelvarSyncSpec(
                    "node_readiness",
                    "tmp_node_readiness",
                    ("dag_id",),
                    ("readiness_color", "rationale"),
                ),
                _RelvarSyncSpec("node_title", "tmp_node_title", ("dag_id",), ("title",)),
                _RelvarSyncSpec("node_code", "tmp_node_code", ("dag_id",), ("node_code",)),
                _RelvarSyncSpec(
                    "node_source_layer", "tmp_node_source_layer", ("dag_id",), ("source_layer",)
                ),
                _RelvarSyncSpec(
                    "node_status_detail", "tmp_node_status_detail", ("dag_id",), ("status_detail",)
                ),
                _RelvarSyncSpec(
                    "node_source_bucket", "tmp_node_source_bucket", ("dag_id",), ("source_bucket",)
                ),
                _RelvarSyncSpec(
                    "dag_edge",
                    "tmp_dag_edge",
                    ("parent_dag_id", "child_dag_id", "edge_kind"),
                    (),
                ),
                _RelvarSyncSpec(
                    "node_term_link",
                    "tmp_node_term_link",
                    ("dag_id", "term_id", "role_kind"),
                    (),
                ),
                _RelvarSyncSpec(
                    "node_obligation",
                    "tmp_node_obligation",
                    ("obligation_id",),
                    ("dag_id", "deficit_kind", "blocking_reason", "priority_rank"),
                ),
                _RelvarSyncSpec(
                    "proof_anchor",
                    "tmp_proof_anchor",
                    ("anchor_id",),
                    ("dag_id", "anchor_kind", "target_ref", "locator_sha256"),
                ),
                _RelvarSyncSpec(
                    "artifact",
                    "tmp_artifact",
                    ("artifact_id",),
                    ("dag_id", "artifact_kind", "content_sha256", "closure_sha256", "toolchain_sha256"),
                ),
                _RelvarSyncSpec(
                    "atlas_document",
                    "tmp_atlas_document",
                    ("rel_path",),
                    ("media_kind", "byte_size", "content_sha256"),
                ),
            )
            for spec in specs:
                ins_n, cls_n = _sync_temporal_relvar(sa_conn, spec, rev_seq, recorded_at_iso)
                total_inserted += ins_n
                total_closed += cls_n

            return Ok(
                IngestReceipt(
                    rev_seq=rev_seq,
                    snapshot_sha256=snapshot.snapshot_sha256,
                    reused_existing_rev=False,
                    node_count=len(snapshot.nodes),
                    edge_count=len(snapshot.edges),
                    term_count=len(snapshot.terms),
                    atlas_file_count=len(snapshot.atlas_documents),
                    rows_inserted=total_inserted,
                    rows_closed=total_closed,
                )
            )
        except (SQLAlchemyError, psycopg.Error) as exc:
            return Err(
                Refusal(
                    StudioErrorCode.PERSISTENCE_ERROR,
                    f"Corpus ingest transaction failed: {exc}",
                    subject=snapshot.snapshot_sha256.value,
                )
            )

    def get_parity_summary(self) -> Result[CorpusParitySummary, Refusal]:
        """Read live database parity counts from v_corpus_parity_summary."""
        try:
            with self.session_factory() as session:
                row = session.execute(
                    text(
                        """
                        SELECT
                            node_count, edge_count, term_count, term_link_count,
                            atlas_file_count, open_obligation_count,
                            derived_count, owed_count, imagined_count
                        FROM codex_studio.v_corpus_parity_summary
                        """
                    )
                ).one()
        except SQLAlchemyError as exc:
            return Err(
                Refusal(
                    StudioErrorCode.PERSISTENCE_ERROR,
                    f"Parity summary query failed: {exc}",
                )
            )

        return Ok(
            CorpusParitySummary(
                node_count=int(row.node_count),
                edge_count=int(row.edge_count),
                term_count=int(row.term_count),
                term_link_count=int(row.term_link_count),
                atlas_file_count=int(row.atlas_file_count),
                open_obligation_count=int(row.open_obligation_count),
                derived_count=int(row.derived_count),
                owed_count=int(row.owed_count),
                imagined_count=int(row.imagined_count),
            )
        )

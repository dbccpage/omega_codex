"""PostgreSQL bulk COPY + set-based SCD Type 2 diff repository for full corpus ingest."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

from sqlalchemy import Engine, text
from sqlalchemy.exc import SQLAlchemyError
from sqlalchemy.orm import Session, sessionmaker

from apps.codex_studio.backend.domain.models import (
    CorpusParitySummary,
    CorpusSnapshot,
    IngestReceipt,
)
from apps.codex_studio.backend.domain.rop import Err, Ok, Refusal, Result, StudioErrorCode


@dataclass(frozen=True, slots=True)
class _RelvarSyncSpec:
    """Declarative specification for synchronizing one 6NF temporal relvar."""

    table_name: str
    temp_name: str
    columns_ddl: str
    key_columns: tuple[str, ...]
    value_columns: tuple[str, ...]


def _load_temp_table(
    raw_cur: Any,
    temp_name: str,
    columns_ddl: str,
    column_names: tuple[str, ...],
    rows: Sequence[tuple[object, ...]],
) -> None:
    raw_cur.execute(f"CREATE TEMP TABLE {temp_name} ({columns_ddl}) ON COMMIT DROP")
    if not rows:
        return
    col_list = ", ".join(column_names)
    with raw_cur.copy(f"COPY {temp_name} ({col_list}) FROM STDIN") as copy:
        for row in rows:
            copy.write_row(row)


def _sync_temporal_relvar(
    sa_conn: Any,
    spec: _RelvarSyncSpec,
    rev_seq: int,
    ts_iso: str,
) -> tuple[int, int]:
    all_cols = spec.key_columns + spec.value_columns
    key_join = " AND ".join(f"tgt.{c} = src.{c}" for c in spec.key_columns)
    val_join = " AND ".join(f"tgt.{c} = src.{c}" for c in spec.value_columns)
    src_select = ", ".join(f"src.{c}" for c in all_cols)
    all_col_list = ", ".join(all_cols)

    close_sql = f"""
        UPDATE codex_studio.{spec.table_name} AS tgt
        SET valid_during = tstzrange(lower(tgt.valid_during), CAST(:ts AS TIMESTAMPTZ), '[)')
        WHERE tgt.is_current
          AND NOT EXISTS (
              SELECT 1 FROM {spec.temp_name} AS src
              WHERE {key_join} AND {val_join}
          )
    """
    closed_res = sa_conn.execute(text(close_sql), {"ts": ts_iso})
    rows_closed = int(closed_res.rowcount or 0)

    insert_sql = f"""
        INSERT INTO codex_studio.{spec.table_name} ({all_col_list}, rev_seq, valid_during)
        SELECT {src_select}, :rev_seq, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')
        FROM {spec.temp_name} AS src
        WHERE NOT EXISTS (
            SELECT 1 FROM codex_studio.{spec.table_name} AS tgt
            WHERE tgt.is_current AND {key_join}
        )
    """
    ins_res = sa_conn.execute(text(insert_sql), {"rev_seq": rev_seq, "ts": ts_iso})
    rows_inserted = int(ins_res.rowcount or 0)
    return rows_inserted, rows_closed


@dataclass(frozen=True, slots=True)
class PostgresCorpusIngestRepository:
    """Set-based SCD Type 2 ingest adapter implementing CorpusIngestRepositoryPort."""

    engine: Engine
    session_factory: sessionmaker[Session]

    def ingest_snapshot(
        self, snapshot: CorpusSnapshot, recorded_at_iso: str
    ) -> Result[IngestReceipt, Refusal]:
        """Apply idempotent bulk COPY + SQL SCD Type 2 diff for the full snapshot."""
        try:
            with self.engine.begin() as sa_conn:
                existing_rev = sa_conn.execute(
                    text(
                        """
                        SELECT rev_seq
                        FROM codex_studio.snapshot_rev
                        WHERE rev_sha256 = :sha
                        """
                    ),
                    {"sha": snapshot.snapshot_sha256.value},
                ).scalar_one_or_none()

                if existing_rev is not None:
                    return Ok(
                        IngestReceipt(
                            rev_seq=int(existing_rev),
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

                latest_row = sa_conn.execute(
                    text(
                        """
                        SELECT
                            COALESCE(MAX(rev_seq), 0) AS max_rev,
                            (MAX(recorded_at) >= CAST(:ts AS TIMESTAMPTZ)) AS non_monotonic
                        FROM codex_studio.snapshot_rev
                        """
                    ),
                    {"ts": recorded_at_iso},
                ).one()
                if bool(latest_row.non_monotonic):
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

                parent_rev_seq = int(latest_row.max_rev)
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
                        "term_id TEXT NOT NULL, statement TEXT NOT NULL",
                        ("term_id", "statement"),
                        [(t.term_id, t.statement) for t in snapshot.terms],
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
                            "anchor_kind TEXT NOT NULL, target_ref TEXT NOT NULL, source_sha256 TEXT NOT NULL"
                        ),
                        ("anchor_id", "dag_id", "anchor_kind", "target_ref", "source_sha256"),
                        [
                            (a.anchor_id, a.dag_id, a.anchor_kind, a.target_ref, a.source_sha256.value)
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
                        SELECT term_id, statement, :rev_seq, CAST(:ts AS TIMESTAMPTZ) FROM tmp_term
                        ON CONFLICT (term_id) DO NOTHING
                        """
                    ),
                    {"rev_seq": rev_seq, "ts": recorded_at_iso},
                )
                total_inserted += int(term_ins.rowcount or 0)

                specs = (
                    _RelvarSyncSpec("node_stage", "tmp_node_stage", "", ("dag_id",), ("stage_key",)),
                    _RelvarSyncSpec("node_statement", "tmp_node_statement", "", ("dag_id",), ("statement",)),
                    _RelvarSyncSpec("node_bucket", "tmp_node_bucket", "", ("dag_id",), ("bucket_code",)),
                    _RelvarSyncSpec(
                        "node_readiness",
                        "tmp_node_readiness",
                        "",
                        ("dag_id",),
                        ("readiness_color", "rationale"),
                    ),
                    _RelvarSyncSpec("node_title", "tmp_node_title", "", ("dag_id",), ("title",)),
                    _RelvarSyncSpec("node_code", "tmp_node_code", "", ("dag_id",), ("node_code",)),
                    _RelvarSyncSpec(
                        "node_source_layer", "tmp_node_source_layer", "", ("dag_id",), ("source_layer",)
                    ),
                    _RelvarSyncSpec(
                        "node_status_detail", "tmp_node_status_detail", "", ("dag_id",), ("status_detail",)
                    ),
                    _RelvarSyncSpec(
                        "node_source_bucket", "tmp_node_source_bucket", "", ("dag_id",), ("source_bucket",)
                    ),
                    _RelvarSyncSpec(
                        "dag_edge",
                        "tmp_dag_edge",
                        "",
                        ("parent_dag_id", "child_dag_id", "edge_kind"),
                        (),
                    ),
                    _RelvarSyncSpec(
                        "node_term_link",
                        "tmp_node_term_link",
                        "",
                        ("dag_id", "term_id", "role_kind"),
                        (),
                    ),
                    _RelvarSyncSpec(
                        "node_obligation",
                        "tmp_node_obligation",
                        "",
                        ("obligation_id",),
                        ("dag_id", "deficit_kind", "blocking_reason", "priority_rank"),
                    ),
                    _RelvarSyncSpec(
                        "proof_anchor",
                        "tmp_proof_anchor",
                        "",
                        ("anchor_id",),
                        ("dag_id", "anchor_kind", "target_ref", "source_sha256"),
                    ),
                    _RelvarSyncSpec(
                        "artifact",
                        "tmp_artifact",
                        "",
                        ("artifact_id",),
                        ("dag_id", "artifact_kind", "content_sha256", "closure_sha256", "toolchain_sha256"),
                    ),
                    _RelvarSyncSpec(
                        "atlas_document",
                        "tmp_atlas_document",
                        "",
                        ("rel_path",),
                        ("media_kind", "byte_size", "content_sha256"),
                    ),
                )
                for spec in specs:
                    if not spec.value_columns:
                        # All-key relation (6NF edge/link): close missing keys, insert brand new keys
                        key_join = " AND ".join(f"tgt.{c} = src.{c}" for c in spec.key_columns)
                        all_col_list = ", ".join(spec.key_columns)
                        src_select = ", ".join(f"src.{c}" for c in spec.key_columns)
                        c_res = sa_conn.execute(
                            text(
                                f"""
                                UPDATE codex_studio.{spec.table_name} AS tgt
                                SET valid_during = tstzrange(lower(tgt.valid_during), CAST(:ts AS TIMESTAMPTZ), '[)')
                                WHERE tgt.is_current
                                  AND NOT EXISTS (SELECT 1 FROM {spec.temp_name} AS src WHERE {key_join})
                                """
                            ),
                            {"ts": recorded_at_iso},
                        )
                        i_res = sa_conn.execute(
                            text(
                                f"""
                                INSERT INTO codex_studio.{spec.table_name} ({all_col_list}, rev_seq, valid_during)
                                SELECT {src_select}, :rev_seq, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')
                                FROM {spec.temp_name} AS src
                                WHERE NOT EXISTS (
                                    SELECT 1 FROM codex_studio.{spec.table_name} AS tgt
                                    WHERE tgt.is_current AND {key_join}
                                )
                                """
                            ),
                            {"rev_seq": rev_seq, "ts": recorded_at_iso},
                        )
                        ins_n, cls_n = int(i_res.rowcount or 0), int(c_res.rowcount or 0)
                    else:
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
        except SQLAlchemyError as exc:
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

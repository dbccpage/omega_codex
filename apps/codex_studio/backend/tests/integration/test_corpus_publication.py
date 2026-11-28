"""Exact regressions for temporal publication, concurrent writers, and receipt custody."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from datetime import UTC, datetime, timedelta
from time import monotonic, sleep
from uuid import uuid4

import pytest
from alembic import command
from alembic.config import Config
from sqlalchemy import Engine, text
from sqlalchemy.dialects.postgresql import Range
from sqlalchemy.exc import IntegrityError

from apps.codex_studio.backend.domain.rop import StudioErrorCode
from apps.codex_studio.backend.domain.services import build_corpus_snapshot
from apps.codex_studio.backend.infrastructure.persistence import (
    PostgresCorpusIngestRepository,
    create_session_factory,
)
from apps.codex_studio.backend.infrastructure.persistence.orm_models import (
    NodeStageRow,
    NodeStatementRow,
)

T1 = "2026-11-24T00:00:00+00:00"
T2 = "2026-11-25T00:00:00+00:00"
T3 = "2026-11-26T00:00:00+00:00"


def _snapshot(*keys: str, definer: str | None = None):
    return build_corpus_snapshot(
        {
            "nodes": [
                {"id": key, "code": key, "title": key, "statement": f"Statement for {key}",
                 "bucket": "DERIVED", "status_detail": "LEAN4_VERIFIED",
                 "holds_on": [], "layer": "1_MINIMAL_CHAIN_CORE", "artifacts": {}}
                for key in keys
            ],
            "edges": [],
            "terms_catalog": {"T": definer} if definer is not None else {},
        },
        (),
        "a" * 64,
    ).unwrap()


def _repository(engine: Engine) -> PostgresCorpusIngestRepository:
    return PostgresCorpusIngestRepository(engine, create_session_factory(engine))


def _node_ids(engine: Engine) -> set[str]:
    with engine.connect() as conn:
        return set(conn.scalars(text("SELECT dag_id FROM codex_studio.v_kwik_node_knowledge")))


def test_tip_reuse_removal_and_restoration(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    a = _snapshot("N-1", "N-2", definer="N-1")
    b = _snapshot("N-2", definer="N-2")
    r1 = repo.ingest_snapshot(a, T1).unwrap()
    replay = repo.ingest_snapshot(a, T2).unwrap()
    assert (replay.rev_seq, replay.reused_existing_rev, replay.rows_closed, replay.rows_inserted) == (
        r1.rev_seq, True, 0, 0
    )
    r2 = repo.ingest_snapshot(b, T2).unwrap()
    assert _node_ids(engine) == {"N-2"}
    assert repo.get_parity_summary().unwrap().node_count == 1
    with engine.connect() as conn:
        assert set(conn.scalars(text(
            "SELECT dag_id FROM codex_studio.kwik_kwio_as_of(CAST(:t AS TIMESTAMPTZ))"
        ), {"t": T2})) == {"N-2"}
    r3 = repo.ingest_snapshot(a, T3).unwrap()
    assert _node_ids(engine) == {"N-1", "N-2"}
    assert not r3.reused_existing_rev
    with engine.connect() as conn:
        assert conn.execute(text(
            "SELECT rev_seq, parent_rev_seq FROM codex_studio.snapshot_rev ORDER BY rev_seq"
        )).all() == [(r1.rev_seq, 0), (r2.rev_seq, r1.rev_seq), (r3.rev_seq, r2.rev_seq)]
        assert list(conn.scalars(text(
            "SELECT defining_dag_id FROM codex_studio.term_definer ORDER BY lower(valid_during)"
        ))) == ["N-1", "N-2", "N-1"]
        assert conn.scalar(text("SELECT statement FROM codex_studio.term WHERE term_id = 'T'")) == "T"


def test_concurrent_ingests_wait_and_publish_one_chain(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    a, b = _snapshot("N-1"), _snapshot("N-2")
    with ThreadPoolExecutor(max_workers=2) as pool:
        with engine.begin() as lock:
            lock.execute(text("SELECT pg_advisory_xact_lock(712438201, 1)"))
            first = pool.submit(repo.ingest_snapshot, a, T1)
            second = pool.submit(repo.ingest_snapshot, b, T2)
            deadline = monotonic() + 10
            with engine.connect() as observer:
                while monotonic() < deadline:
                    observer.execute(text("SELECT pg_stat_clear_snapshot()"))
                    waiting = observer.scalar(text(
                        "SELECT count(*) FROM pg_stat_activity WHERE datname = current_database() "
                        "AND wait_event_type = 'Lock' AND wait_event = 'advisory'"
                    ))
                    if waiting == 2:
                        break
                    sleep(0.02)
                assert waiting == 2
        first_result, second_result = first.result(15), second.result(15)
    last = second_result.unwrap()
    assert _node_ids(engine) == {"N-2"}
    if first_result.is_ok:
        parent = first_result.unwrap().rev_seq
        expected = [(parent, 0), (last.rev_seq, parent)]
    else:
        assert "strictly greater" in first_result.unwrap_err().message
        expected = [(last.rev_seq, 0)]
    with engine.connect() as conn:
        assert conn.execute(text(
            "SELECT rev_seq, parent_rev_seq FROM codex_studio.snapshot_rev ORDER BY rev_seq"
        )).all() == expected


def test_copy_error_refuses_and_rolls_back(clean_corpus_engine: Engine) -> None:
    repo = _repository(clean_corpus_engine)
    valid = _snapshot("N-1")
    bad = replace(valid, nodes=(replace(valid.nodes[0], statement="bad\0statement"),))
    assert repo.ingest_snapshot(bad, T1).unwrap_err().code is StudioErrorCode.PERSISTENCE_ERROR
    with clean_corpus_engine.connect() as conn:
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.snapshot_rev")) == 0
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.node_presence")) == 0
    assert repo.ingest_snapshot(valid, T1).is_ok


def test_live_as_of_and_receipt_ownership(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    snapshot = _snapshot("N-1", "N-2")
    repo.ingest_snapshot(snapshot, T1).unwrap()
    future = datetime.now(UTC) + timedelta(days=1)
    with engine.begin() as conn:
        for owner, time in (("N-2", T2), ("N-1", future.isoformat())):
            conn.execute(text(
                """
                INSERT INTO codex_studio.receipt
                    (receipt_id, artifact_id, dag_id, tool_kind, status_code,
                     verified_closure_sha256, toolchain_sha256, command_line, exit_code, verified_at)
                SELECT :receipt, artifact_id, :owner, 'lean4', 'PASS',
                       closure_sha256, toolchain_sha256, 'test receipt', 0, CAST(:stamp AS TIMESTAMPTZ)
                FROM codex_studio.artifact WHERE artifact_id = 'dag:N-1'
                """
            ), {"receipt": uuid4(), "owner": owner, "stamp": time})
        assert conn.scalar(text(
            "SELECT freshness_state FROM codex_studio.v_artifact_receipt_freshness WHERE dag_id = 'N-1'"
        )) == "MISSING_RECEIPT"
        assert conn.scalar(text(
            "SELECT fresh_receipt_count FROM codex_studio.kwik_kwio_as_of(CAST(:t AS TIMESTAMPTZ)) "
            "WHERE dag_id = 'N-1'"
        ), {"t": T3}) == 0
        assert conn.scalar(text(
            "SELECT fresh_receipt_count FROM codex_studio.kwik_kwio_as_of(:t) WHERE dag_id = 'N-1'"
        ), {"t": future}) == 1
        assert conn.execute(text(
            "SELECT * FROM codex_studio.v_kwik_node_knowledge ORDER BY dag_id"
        )).all() == conn.execute(text(
            "SELECT * FROM codex_studio.kwik_kwio_as_of(now()) ORDER BY dag_id"
        )).all()
    repo.ingest_snapshot(_snapshot("N-2"), future.isoformat()).unwrap()
    assert _node_ids(engine) == {"N-1", "N-2"}
    with engine.connect() as conn:
        assert set(conn.scalars(text(
            "SELECT dag_id FROM codex_studio.kwik_kwio_as_of(:t)"
        ), {"t": future})) == {"N-2"}


def test_orm_insert_reads_generated_columns(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    rev = _repository(engine).ingest_snapshot(_snapshot("N-1"), T1).unwrap()
    with create_session_factory(engine).begin() as session:
        session.execute(text("INSERT INTO codex_studio.dag_node(dag_id) VALUES ('N-2')"))
        stage = NodeStageRow(
            dag_id="N-2", stage_key="s01_floor", rev_seq=rev.rev_seq,
            valid_during=Range(datetime.fromisoformat(T1), datetime.fromisoformat(T2)),
        )
        statement = NodeStatementRow(
            dag_id="N-2", statement="Finite correspondence", rev_seq=rev.rev_seq,
            valid_during=stage.valid_during,
        )
        session.add_all([stage, statement])
        session.flush()
        assert stage.is_current is False
        assert statement.is_current is False
        assert "finit" in statement.statement_tsv


def test_empty_downgrade_and_upgrade_preserve_edge_constraints(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    cfg = Config("apps/codex_studio/alembic.ini")
    cfg.set_main_option("sqlalchemy.url", engine.url.render_as_string(hide_password=False))
    command.downgrade(cfg, "0001_codex_studio_6nf_core")
    with engine.connect() as conn:
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.edge_kind_catalog")) == 6
        assert conn.scalar(text("SELECT to_regclass('codex_studio.term_definer')")) is None
    command.upgrade(cfg, "head")
    with engine.begin() as conn:
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.edge_kind_catalog")) == 9
    with pytest.raises(IntegrityError), engine.begin() as conn:
        conn.execute(text("UPDATE codex_studio.edge_kind_catalog SET description = '' WHERE edge_kind = 'derives'"))

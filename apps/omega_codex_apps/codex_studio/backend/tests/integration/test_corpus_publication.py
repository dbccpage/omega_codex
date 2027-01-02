"""Exact regressions for temporal publication, concurrent writers, and receipt custody."""

from __future__ import annotations

import contextlib
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from datetime import UTC, datetime, timedelta
from io import StringIO
from pathlib import Path
from time import monotonic, sleep
from uuid import uuid4

import pytest
from alembic import command
from alembic.config import Config
from sqlalchemy import Engine, create_engine, text
from sqlalchemy.dialects.postgresql import Range
from sqlalchemy.engine import make_url
from sqlalchemy.exc import IntegrityError

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import StudioErrorCode
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.services import build_corpus_snapshot
from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence import (
    PostgresCorpusIngestRepository,
    create_session_factory,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence.orm_models import (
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


@pytest.mark.parametrize("isolation_level", ["READ COMMITTED", "REPEATABLE READ"])
def test_concurrent_ingests_wait_and_publish_one_chain(
    clean_corpus_engine: Engine, isolation_level: str
) -> None:
    engine = clean_corpus_engine
    option = isolation_level.lower().replace(" ", r"\ ")
    writer_engine = create_engine(
        engine.url, connect_args={"options": "-c default_transaction_isolation=" + option}
    )
    repo = _repository(writer_engine)
    a, b = _snapshot("N-1"), _snapshot("N-2")
    with contextlib.ExitStack() as cleanup:
        cleanup.callback(writer_engine.dispose)
        pool = cleanup.enter_context(ThreadPoolExecutor(max_workers=2))
        with writer_engine.connect() as writer:
            assert writer.scalar(text("SHOW default_transaction_isolation")) == isolation_level.lower()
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
                assert waiting == 2, [
                    future.result() for future in (first, second) if future.done()
                ]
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
    cfg = _alembic_config(engine)
    command.downgrade(cfg, "0001_codex_studio_6nf_core")
    with engine.connect() as conn:
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.edge_kind_catalog")) == 6
        assert conn.scalar(text("SELECT to_regclass('codex_studio.term_definer')")) is None
    command.upgrade(cfg, "head")
    with engine.begin() as conn:
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.edge_kind_catalog")) == 9
    with pytest.raises(IntegrityError), engine.begin() as conn:
        conn.execute(text("UPDATE codex_studio.edge_kind_catalog SET description = '' WHERE edge_kind = 'derives'"))


def _alembic_config(engine: Engine) -> Config:
    cfg = Config("omega_engine_applications/omega_codex_apps/codex_studio/alembic.ini")
    cfg.set_main_option("sqlalchemy.url", engine.url.render_as_string(hide_password=False))
    return cfg


def _binding_snapshot(
    *,
    core_definer: str = "N-1",
    aux_definer: str = "N-2",
    n1_statement: str = "Statement for N-1",
):
    defines = {"N-1": [], "N-2": [], "N-3": [], "N-H": [], "N-4": [], "N-S": ["T_SELF"]}
    defines[core_definer].append("T_CORE")
    defines[aux_definer].append("T_AUX")
    holds = {
        "N-1": [],
        "N-2": [],
        "N-3": ["T_CORE", "T_AUX"],
        "N-H": ["T_CORE"],
        "N-4": [],
        "N-S": ["T_SELF"],
    }
    return build_corpus_snapshot(
        {
            "nodes": [
                {
                    "id": dag_id,
                    "code": dag_id,
                    "title": dag_id,
                    "statement": n1_statement if dag_id == "N-1" else f"Statement for {dag_id}",
                    "bucket": "DERIVED",
                    "status_detail": "LEAN4_VERIFIED",
                    "holds_on": holds[dag_id],
                    "defines_terms": defines[dag_id],
                    "layer": "1_MINIMAL_CHAIN_CORE",
                    "artifacts": {},
                }
                for dag_id in ("N-1", "N-2", "N-3", "N-H", "N-4", "N-S")
            ],
            "edges": [
                {"from": "N-1", "to": "N-3", "kind": "supplies_terms"},
                {"from": "N-2", "to": "N-3", "kind": "supplies_terms"},
            ],
            "terms_catalog": {"T_CORE": core_definer, "T_AUX": aux_definer, "T_SELF": "N-S"},
        },
        (),
        "a" * 64,
    ).unwrap()


def _record_pass_receipt(engine: Engine, artifact_id: str, owner: str) -> None:
    with engine.begin() as conn:
        inserted = conn.execute(text(
            """
            INSERT INTO codex_studio.receipt
                (receipt_id, artifact_id, dag_id, tool_kind, status_code,
                 verified_closure_sha256, toolchain_sha256, command_line, exit_code, verified_at)
            SELECT :receipt, artifact_id, :owner, 'lean4', 'PASS',
                   closure_sha256, toolchain_sha256, 'test receipt', 0, CAST(:stamp AS TIMESTAMPTZ)
            FROM codex_studio.artifact
            WHERE artifact_id = :artifact AND is_current
            """
        ), {"receipt": uuid4(), "owner": owner, "artifact": artifact_id, "stamp": T2})
        assert inserted.rowcount == 1


def _receipt_projection(engine: Engine, dag_id: str) -> tuple[str, str, int, int]:
    with engine.connect() as conn:
        freshness = conn.scalar(text(
            "SELECT freshness_state FROM codex_studio.v_artifact_receipt_freshness WHERE dag_id = :dag"
        ), {"dag": dag_id})
        color, fresh, stale = conn.execute(text(
            """
            SELECT readiness_color, fresh_receipt_count, stale_receipt_count
            FROM codex_studio.v_kwik_node_knowledge WHERE dag_id = :dag
            """
        ), {"dag": dag_id}).one()
    return freshness, color, fresh, stale


def test_term_definition_changes_invalidate_only_affected_receipts(
    clean_corpus_engine: Engine,
) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    original = _binding_snapshot()
    repo.ingest_snapshot(original, T1).unwrap()
    for dag_id in ("N-3", "N-H", "N-4", "N-S"):
        _record_pass_receipt(engine, f"dag:{dag_id}", dag_id)
    unchanged = repo.ingest_snapshot(original, T2).unwrap()
    assert unchanged.reused_existing_rev is True
    for dag_id in ("N-3", "N-H", "N-4", "N-S"):
        assert _receipt_projection(engine, dag_id) == ("FRESH", "green", 1, 0)

    stated = _binding_snapshot(n1_statement="Statement for N-1 changed")
    stated_result = repo.ingest_snapshot(stated, T3).unwrap()
    assert stated_result.reused_existing_rev is False
    assert _receipt_projection(engine, "N-3") == ("STALE_CLOSURE", "yellow", 0, 1)
    assert _receipt_projection(engine, "N-H") == ("FRESH", "green", 1, 0)
    assert _receipt_projection(engine, "N-S") == ("FRESH", "green", 1, 0)
    assert _receipt_projection(engine, "N-4") == ("FRESH", "green", 1, 0)


def test_term_ownership_swap_stales_holders_and_keeps_unrelated_receipts(
    clean_corpus_engine: Engine,
) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    original = _binding_snapshot()
    swapped = _binding_snapshot(core_definer="N-2", aux_definer="N-1")
    assert original.snapshot_sha256 != swapped.snapshot_sha256
    by_id = {artifact.dag_id: artifact for artifact in original.artifacts}
    swapped_by_id = {artifact.dag_id: artifact for artifact in swapped.artifacts}
    assert by_id["N-4"].content_sha256 == swapped_by_id["N-4"].content_sha256
    assert by_id["N-S"].closure_sha256 == swapped_by_id["N-S"].closure_sha256
    assert by_id["N-3"].closure_sha256 != swapped_by_id["N-3"].closure_sha256
    assert by_id["N-H"].content_sha256 != swapped_by_id["N-H"].content_sha256
    repo.ingest_snapshot(original, T1).unwrap()
    for dag_id in ("N-3", "N-H", "N-4", "N-S"):
        _record_pass_receipt(engine, f"dag:{dag_id}", dag_id)
    published = repo.ingest_snapshot(swapped, T3).unwrap()
    assert published.reused_existing_rev is False
    with engine.connect() as conn:
        owners = dict(conn.execute(text(
            "SELECT term_id, defining_dag_id FROM codex_studio.term_definer WHERE is_current"
        )).all())
    assert owners == {"T_CORE": "N-2", "T_AUX": "N-1", "T_SELF": "N-S"}
    assert _receipt_projection(engine, "N-3") == ("STALE_CLOSURE", "yellow", 0, 1)
    assert _receipt_projection(engine, "N-H") == ("STALE_CLOSURE", "yellow", 0, 1)
    assert _receipt_projection(engine, "N-4") == ("FRESH", "green", 1, 0)
    assert _receipt_projection(engine, "N-S") == ("FRESH", "green", 1, 0)


def test_head_to_base_to_head_preserves_revision_metadata(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    cfg = _alembic_config(engine)
    command.downgrade(cfg, "base")
    with engine.connect() as conn:
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.alembic_version")) == 0
        assert conn.scalar(text("SELECT to_regclass('codex_studio.dag_node')")) is None
        assert conn.scalar(text("SELECT to_regclass('codex_studio.stage_catalog')")) is None
        assert conn.scalar(text("SELECT 1 FROM pg_namespace WHERE nspname = 'codex_studio'")) == 1
    command.upgrade(cfg, "head")
    with engine.connect() as conn:
        assert conn.scalar(text("SELECT version_num FROM codex_studio.alembic_version")) == (
            "0002_corpus_and_atlas"
        )
        assert conn.scalar(text("SELECT count(*) FROM codex_studio.edge_kind_catalog")) == 9
        assert conn.scalar(text("SELECT to_regclass('codex_studio.term_definer')")) is not None
        assert conn.scalar(text("SELECT to_regclass('codex_studio.v_kwik_node_knowledge')")) is not None


def test_offline_upgrade_sql_applies_to_an_empty_database(pg_database_url: str) -> None:
    db_root = pg_database_url.rsplit("/", 1)[0]
    admin = create_engine(db_root + "/postgres", isolation_level="AUTOCOMMIT")
    name = f"studio_offline_{uuid4().hex}"
    empty_url = f"{db_root}/{name}"
    engine = None
    script_path = Path(os.environ.get("TEMP", ".")) / f"{name}.sql"
    try:
        with admin.connect() as conn:
            conn.execute(text(f"CREATE DATABASE {name}"))
        cfg = Config("omega_engine_applications/omega_codex_apps/codex_studio/alembic.ini")
        cfg.set_main_option("sqlalchemy.url", empty_url)
        buffer = StringIO()
        with contextlib.redirect_stdout(buffer):
            command.upgrade(cfg, "head", sql=True)
        script = buffer.getvalue()
        assert script.index("CREATE SCHEMA IF NOT EXISTS codex_studio") < script.index(
            "CREATE TABLE codex_studio.alembic_version"
        )
        url = make_url(empty_url)
        script_path.write_text(script, encoding="utf-8")
        psql = Path(os.environ.get("CODEX_STUDIO_PG_BIN", r"C:\Program Files\PostgreSQL\19\bin")) / "psql.exe"
        completed = subprocess.run(
            [
                str(psql),
                "-h", str(url.host),
                "-p", str(url.port),
                "-U", url.username or "postgres",
                "-d", name,
                "-v", "ON_ERROR_STOP=1",
                "-f", str(script_path),
            ],
            check=False,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        assert completed.returncode == 0, completed.stderr
        engine = create_engine(empty_url)
        with engine.connect() as conn:
            assert conn.scalar(text("SELECT version_num FROM codex_studio.alembic_version")) == (
                "0002_corpus_and_atlas"
            )
            assert conn.scalar(text("SELECT count(*) FROM codex_studio.stage_catalog")) == 15
            assert conn.scalar(text("SELECT to_regclass('codex_studio.term_definer')")) is not None
    finally:
        if engine is not None:
            engine.dispose()
        with admin.connect() as conn:
            conn.execute(text(
                "SELECT pg_terminate_backend(pid) FROM pg_stat_activity WHERE datname = :name"
            ), {"name": name})
            conn.execute(text(f"DROP DATABASE IF EXISTS {name}"))
        admin.dispose()
        if script_path.exists():
            script_path.unlink()


def test_shared_connection_commit_covers_corpus_and_query_projection(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    snapshot = _snapshot("N-1")
    with engine.begin() as connection:
        connection.execute(text("CREATE TABLE public.shared_query_publication (revision TEXT PRIMARY KEY)"))
    with engine.begin() as connection:
        result = repo.ingest_snapshot_on_connection(connection, snapshot, T1).unwrap()
        assert connection.in_transaction()
        raw = connection.connection.dbapi_connection
        raw.execute("INSERT INTO public.shared_query_publication VALUES (%s)", ("git-edition",))
        assert connection.scalar(text("SELECT count(*) FROM codex_studio.snapshot_rev")) == 1
        with engine.connect() as observer:
            assert observer.scalar(text("SELECT count(*) FROM codex_studio.snapshot_rev")) == 0
            assert observer.scalar(text("SELECT count(*) FROM public.shared_query_publication")) == 0
    with engine.connect() as observer:
        assert observer.scalar(text("SELECT count(*) FROM codex_studio.snapshot_rev")) == 1
        assert observer.scalar(text("SELECT count(*) FROM public.shared_query_publication")) == 1
    repeated = repo.ingest_snapshot(snapshot, T2).unwrap()
    assert repeated.reused_existing_rev
    assert repeated.rev_seq == result.rev_seq


def test_shared_connection_rollback_covers_corpus_and_query_projection(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    with engine.begin() as connection:
        connection.execute(text("CREATE TABLE public.shared_query_publication (revision TEXT PRIMARY KEY)"))
    with pytest.raises(RuntimeError, match="query publication refused"), engine.begin() as connection:

        repo.ingest_snapshot_on_connection(connection, _snapshot("N-1"), T1).unwrap()
        raw = connection.connection.dbapi_connection
        raw.execute("INSERT INTO public.shared_query_publication VALUES (%s)", ("git-edition",))
        raise RuntimeError("query publication refused")
    with engine.connect() as observer:
        assert observer.scalar(text("SELECT count(*) FROM codex_studio.snapshot_rev")) == 0
        assert observer.scalar(text("SELECT count(*) FROM codex_studio.node_presence")) == 0
        assert observer.scalar(text("SELECT count(*) FROM public.shared_query_publication")) == 0


def test_shared_connection_typed_refusal_allows_caller_to_roll_back(clean_corpus_engine: Engine) -> None:
    engine = clean_corpus_engine
    repo = _repository(engine)
    valid = _snapshot("N-1")
    bad = replace(valid, nodes=(replace(valid.nodes[0], statement="bad\0statement"),))
    with pytest.raises(RuntimeError, match="corpus publication refused"), engine.begin() as connection:

        result = repo.ingest_snapshot_on_connection(connection, bad, T1)
        assert result.is_err
        assert result.unwrap_err().code is StudioErrorCode.PERSISTENCE_ERROR
        raise RuntimeError("corpus publication refused")
    with engine.connect() as observer:
        assert observer.scalar(text("SELECT count(*) FROM codex_studio.snapshot_rev")) == 0
        assert observer.scalar(text("SELECT count(*) FROM codex_studio.node_presence")) == 0
    assert repo.ingest_snapshot(valid, T1).is_ok

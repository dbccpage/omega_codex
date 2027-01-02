"""Direct Git -> PostgreSQL tests; all writes use disposable PostgreSQL 19 databases."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path

import psycopg
import pytest

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers.container import AtlasContainer
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.git_dag_projection import committed_dag
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_git_dag_sync import (
    PostgresGitDagSync,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_memory_store import (
    PostgresResearchMemoryStore,
)

ROOT = Path(__file__).resolve().parents[6]
BASE_SCHEMA = ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas/supabase_research_memory_schema.sql"


def _write(repo: Path, name: str, value) -> bytes:
    path = repo / name
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (
        (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
        if not isinstance(value, str)
        else value.encode()
    )
    path.write_bytes(raw)
    return raw


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def _source(tmp_path: Path) -> tuple[Path, str]:
    repo = tmp_path / "committed-source"
    repo.mkdir()
    _git(repo, "init", "-q")
    ids = ["DER-01", "DER-02"]
    nodes = [
        {
            "id": identifier,
            "code": identifier,
            "title": identifier,
            "statement": f"Statement {identifier}",
            "bucket": "DERIVED",
            "status_detail": "LEAN4_VERIFIED",
            "holds_on": [] if index == 0 else ["T"],
            "defines_terms": ["T"] if index == 0 else [],
            "layer": "1_MINIMAL_CHAIN_CORE",
            "artifacts": {},
        }
        for index, identifier in enumerate(ids)
    ]
    edge_id = "EDGE::DER-01::derives::DER-02"
    dag = {
        "nodes": nodes,
        "edges": [{"from": ids[0], "to": ids[1], "kind": "derives"}],
        "terms_catalog": {"T": ids[0]},
    }
    raw = _write(repo, "dag/derivation_dag.json", dag)
    _write(
        repo,
        "dag/v2/manifest.json",
        {"migrated_from_v1_sha256": hashlib.sha256(raw).hexdigest()},
    )
    _write(repo, "dag/derivations/lean_receipt_relocations.json", {})
    _write(repo, "dag/taxonomy/vocabulary.json", [])
    _write(repo, "dag/taxonomy/dag_subjects.tsv", "dag_id\tprimary\tsecondary\n")
    for index, n in enumerate(nodes):
        _write(
            repo,
            f"dag/v2/nodes/00/{n['id'].lower()}.json",
            {
                **n,
                "artifacts": [],
                "gate_status": "LEGACY_UNATTESTED",
                "revision": 1,
                "incoming_edge_ids": [edge_id] if index else [],
                "outgoing_edge_ids": [] if index else [edge_id],
                "statement_sha256": hashlib.sha256(n["statement"].encode()).hexdigest(),
            },
        )
    _write(
        repo,
        "dag/v2/edges/00/edge.json",
        {
            "edge_id": edge_id,
            "from_id": ids[0],
            "to_id": ids[1],
            "kind": "derives",
            "is_deductive": True,
            "gate_status": "LEGACY_UNATTESTED",
        },
    )
    _write(repo, "lean-toolchain", "leanprover/lean4:v4.33.0\n")
    _write(repo, "atlas/README.md", "# Test-only source edition\n")
    _git(repo, "add", "--", "dag", "atlas", "lean-toolchain")
    _git(
        repo,
        "-c",
        "user.name=Fixture",
        "-c",
        "user.email=fixture@example.invalid",
        "commit",
        "--no-gpg-sign",
        "-qm",
        "Test-only committed DAG",
    )
    return repo, _git(repo, "rev-parse", "HEAD")


@pytest.mark.parametrize("gate_status", ["LEGACY_UNATTESTED", "OWED"])
def test_dry_run_rejects_duplicate_v2_node_id(tmp_path: Path, gate_status: str) -> None:
    repo, revision = _source(tmp_path)
    sync = PostgresGitDagSync("")
    baseline = sync.sync(repo, revision, dry_run=True)
    assert (baseline["claims"], baseline["writes"]) == (2, 0)

    duplicate = json.loads((repo / "dag/v2/nodes/00/der-02.json").read_bytes())
    duplicate["gate_status"] = gate_status
    _write(repo, "dag/v2/nodes/ff/duplicate.json", duplicate)
    _git(repo, "add", "dag/v2/nodes")
    _git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
         "commit", "--no-gpg-sign", "-qm", "Duplicate DER-02")
    with pytest.raises(ValueError, match="Duplicate DAG v2 node ID.*DER-02"):
        sync.sync(repo, "HEAD", dry_run=True)


@pytest.fixture
def direct_store(clean_corpus_engine):
    dsn = clean_corpus_engine.url.render_as_string(hide_password=False).replace(
        "postgresql+psycopg://", "postgresql://", 1
    )
    with psycopg.connect(dsn) as conn:
        conn.execute(BASE_SCHEMA.read_text())
    return dsn, PostgresGitDagSync(dsn)


def test_direct_sync_publishes_complete_cards_and_both_projections_once(
    direct_store, tmp_path
):
    dsn, writer = direct_store
    repo, revision = _source(tmp_path)
    before = {p.relative_to(repo) for p in repo.rglob("*") if p.is_file()}
    result = writer.sync(repo, revision, batch_size=1)
    assert result["counts"]["claim_versions"] == 2
    assert result["counts"]["edge_transitions"] == 1
    assert result["max_batch_rows"] == 1
    with psycopg.connect(dsn) as conn:
        assert conn.execute(
            "SELECT is_published FROM omega_memory.snapshots"
        ).fetchone() == (True,)
        assert conn.execute(
            "SELECT count(*) FROM codex_studio.snapshot_rev"
        ).fetchone() == (1,)
        assert conn.execute(
            "SELECT card_json->>'statement' FROM omega_memory.claim_versions WHERE claim_id='DER-02'"
        ).fetchone() == ("Statement DER-02",)
        assert conn.execute(
            "SELECT count(*) FROM omega_memory.claim_sections"
        ).fetchone() == (2,)
    replay = writer.sync(repo, revision)
    assert replay["reused_existing"] is True
    assert replay["studio_rev_seq"] == result["studio_rev_seq"]
    assert {p.relative_to(repo) for p in repo.rglob("*") if p.is_file()} == before
    store = PostgresResearchMemoryStore(dsn)
    assert (
        store.get_result("DER-02", follow_discharge=False).unwrap()["result_card"][
            "statement"
        ]
        == "Statement DER-02"
    )
    assert store.get_dependencies("DER-02").unwrap()["root_result_id"] == "DER-02"


def test_failure_after_all_copy_rows_rolls_back_both_schemas(direct_store, tmp_path):
    dsn, writer = direct_store
    repo, revision = _source(tmp_path)

    def fail(conn, target):
        with psycopg.connect(dsn) as observer:
            assert observer.execute(
                "SELECT count(*) FROM omega_memory.snapshots"
            ).fetchone() == (0,)
            assert observer.execute(
                "SELECT count(*) FROM codex_studio.snapshot_rev"
            ).fetchone() == (0,)
        assert target == revision
        raise ValueError("forced publication failure")

    with pytest.raises(ValueError, match="forced publication"):
        writer.sync(repo, revision, before_publish=fail)
    with psycopg.connect(dsn) as conn:
        assert conn.execute(
            "SELECT count(*) FROM omega_memory.snapshots"
        ).fetchone() == (0,)
        assert conn.execute(
            "SELECT count(*) FROM codex_studio.snapshot_rev"
        ).fetchone() == (0,)


def test_same_revision_semantic_database_drift_is_rejected(direct_store, tmp_path):
    dsn, writer = direct_store
    repo, revision = _source(tmp_path)
    writer.sync(repo, revision)
    with psycopg.connect(dsn) as conn:
        conn.execute(
            "UPDATE omega_memory.claim_versions SET statement='Changed answer' WHERE claim_id='DER-02'"
        )
    with pytest.raises(ValueError, match="changed in PostgreSQL"):
        writer.sync(repo, revision)


def test_committed_sync_ignores_dirty_source_and_rejects_stale_hash(tmp_path):
    repo, revision = _source(tmp_path)
    path = repo / "dag/derivation_dag.json"
    path.write_text("not the committed graph")
    with committed_dag(repo, revision) as projection:
        assert projection.nodes["DER-02"]["statement"] == "Statement DER-02"
    node_path = repo / "dag/v2/nodes/00/der-02.json"
    node = json.loads(node_path.read_text())
    node["statement_sha256"] = "0" * 64
    node_path.write_text(json.dumps(node))
    _git(repo, "add", "--", str(node_path))
    _git(
        repo,
        "-c",
        "user.name=Fixture",
        "-c",
        "user.email=fixture@example.invalid",
        "commit",
        "--no-gpg-sign",
        "-qm",
        "Invalid test-only statement hash",
    )
    with pytest.raises(ValueError, match="Stale statement hash"), committed_dag(repo, "HEAD"):
        pass


def test_postgres_default_and_sqlite_requires_explicit_selection(tmp_path, monkeypatch):
    repo, _ = _source(tmp_path)
    monkeypatch.setenv(
        "CODEX_STUDIO_DATABASE_URL", "postgresql://postgres@127.0.0.1:9/test_only"
    )
    default = AtlasContainer(repo)
    assert isinstance(default.store, PostgresResearchMemoryStore)
    assert default.backend == "postgres"
    with pytest.raises(ValueError, match="explicit offline SQLite"):
        default.build_memory_db()
    cache = tmp_path / "offline.sqlite3"
    assert AtlasContainer(repo, db_path=cache).backend == "sqlite"
    assert not cache.exists()


def _change_statement(repo: Path, statement: str) -> str:
    graph = json.loads((repo / "dag/derivation_dag.json").read_text())
    graph["nodes"][1]["statement"] = statement
    raw = _write(repo, "dag/derivation_dag.json", graph)
    node_path = "dag/v2/nodes/00/der-02.json"
    node = json.loads((repo / node_path).read_text())
    node["statement"] = statement
    node["statement_sha256"] = hashlib.sha256(statement.encode()).hexdigest()
    _write(repo, node_path, node)
    _write(
        repo,
        "dag/v2/manifest.json",
        {"migrated_from_v1_sha256": hashlib.sha256(raw).hexdigest()},
    )
    _git(repo, "add", "--", "dag")
    _git(
        repo,
        "-c",
        "user.name=Fixture",
        "-c",
        "user.email=fixture@example.invalid",
        "commit",
        "--no-gpg-sign",
        "-qm",
        "Changed test-only statement",
    )
    return _git(repo, "rev-parse", "HEAD")


def test_delayed_old_precheck_cannot_rewind_newer_studio_tip(direct_store, tmp_path):
    dsn, writer = direct_store
    repo, old = _source(tmp_path)
    writer.sync(repo, old)
    newer = _change_statement(repo, "Newer current answer")
    writer.sync(repo, newer)

    class DelayedPrecheck(PostgresGitDagSync):
        first = True

        def _existing(self, conn, projection):
            if self.first:
                self.first = False
                return (
                    None  # Equivalent to the read made before the first A publication.
                )
            return super()._existing(conn, projection)

    assert DelayedPrecheck(dsn).sync(repo, old)["reused_existing"] is True
    with psycopg.connect(dsn) as conn:
        assert conn.execute(
            "SELECT count(*) FROM codex_studio.snapshot_rev"
        ).fetchone() == (2,)
        current = conn.execute(
            "SELECT statement FROM codex_studio.node_statement "
            "WHERE dag_id='DER-02' AND upper(valid_during)='infinity'::timestamptz"
        ).fetchone()
        assert current == ("Newer current answer",)
    assert PostgresResearchMemoryStore(dsn).resolve_snapshot().unwrap() == newer


def test_self_consistent_v2_kind_change_cannot_disagree_with_v1(direct_store, tmp_path):
    from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_git_dag_sync import _edge_rows

    _, writer = direct_store
    repo, _ = _source(tmp_path)
    path = "dag/v2/edges/00/edge.json"
    edge = json.loads((repo / path).read_text())
    old_id = edge["edge_id"]
    edge.update(
        kind="motivates_bridge",
        is_deductive=False,
        edge_id="EDGE::DER-01::motivates_bridge::DER-02",
    )
    _write(repo, path, edge)
    for node_path in (repo / "dag/v2/nodes/00").glob("*.json"):
        node = json.loads(node_path.read_text())
        for key in ("incoming_edge_ids", "outgoing_edge_ids"):
            node[key] = [edge["edge_id"] if e == old_id else e for e in node[key]]
        node_path.write_text(json.dumps(node))
    _git(repo, "add", "--", "dag")
    _git(
        repo,
        "-c",
        "user.name=Fixture",
        "-c",
        "user.email=fixture@example.invalid",
        "commit",
        "--no-gpg-sign",
        "-qm",
        "Coherent but divergent v2 test graph",
    )
    with pytest.raises(ValueError, match="tuples differ"):
        writer.sync(repo, "HEAD", dry_run=True)
    with (
        committed_dag(repo) as projection,
        pytest.raises(ValueError, match="tuples differ"),
    ):
        list(_edge_rows(projection))


def test_multiline_statement_chunk_citations_stay_on_physical_json_line(tmp_path):
    from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_git_dag_sync import _chunk_rows

    repo, _ = _source(tmp_path)
    revision = _change_statement(
        repo, "First decoded line\nSecond decoded line\nThird decoded line"
    )
    with committed_dag(repo, revision) as projection:
        expected = next(
            s["line_span"]
            for s in projection.sections()
            if s["asserted_claims"] == ["DER-02"]
        )
        rows = [
            r for r in _chunk_rows(projection) if r["asserted_claims"] == ["DER-02"]
        ]
        assert rows and all([r["line_start"], r["line_end"]] == expected for r in rows)


def test_full_repaired_committed_dag_streams_without_a_bundle(direct_store):
    dsn, writer = direct_store
    revision = "3a7fb2158a63a21fed2a9ecc4072d3cc266e4df2"
    result = writer.sync(ROOT, revision, batch_size=128)
    assert result["counts"]["claim_versions"] == 4802
    assert result["counts"]["edge_transitions"] == 11231
    assert result["max_batch_rows"] <= 128
    assert result["counts"]["dag_receipt_refs"] >= 3
    with psycopg.connect(dsn) as conn:
        for identifier in ("DER-9702", "DER-9703", "DER-9705"):
            card = conn.execute(
                "SELECT card_json FROM omega_memory.claim_versions WHERE claim_id=%s AND claim_version=%s",
                (identifier, revision),
            ).fetchone()[0]
            assert card["evidence_state"]["rust_current_receipt"] is True
            assert card["receipt_binding_scope"] == "EXPLICIT_CURRENT_MANIFEST_HELPER_AND_RECORDER"
        row = conn.execute(
            "SELECT convert_from(b.body,'UTF8')::jsonb->>'result' "
            "FROM omega_memory.dag_receipt_refs r JOIN omega_memory.dag_receipt_blobs b USING(content_sha256) "
            "WHERE r.snapshot_revision=%s AND r.source_path LIKE '%%/current/v2/test_f2_score_bounds.json'",
            (revision,),
        ).fetchone()
        assert row == ("PASS",)

def _attach_inline_doc(repo: Path) -> str:
    edge_path = "dag/v2/edges/00/edge.json"
    edge = json.loads((repo / edge_path).read_text())
    edge["edge_terms_docs"] = [{
        "doc_id": "DOC::test-edge",
        "title": "Terms needed for this test edge",
        "rationale": "The test edge uses term T on the same sheets.",
        "rule_ids": ["R-test"],
        "terms_applied": ["T"],
        "countermodels_and_excluded_scope": ["No authority beyond these terms"],
        "witness_locators": [{
            "kind": "external_uri",
            "role": "edge_witness",
            "scheme": "url",
            "uri": "https://example.invalid/test-witness",
            "identifier": "test-witness",
        }],
        "approval_status": "PENDING",
        "doc_sha256": "a" * 64,
    }]
    _write(repo, edge_path, edge)
    _git(repo, "add", "--", "dag")
    _git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
         "commit", "--no-gpg-sign", "-qm", "Inline-only test edge terms")
    return _git(repo, "rev-parse", "HEAD")


def test_inline_edge_terms_and_witnesses_survive_without_document_directory(
    direct_store, tmp_path
):
    dsn, writer = direct_store
    repo, _ = _source(tmp_path)
    revision = _attach_inline_doc(repo)
    result = writer.sync(repo, revision)
    assert result["counts"]["edge_terms_docs"] == 1
    with psycopg.connect(dsn) as conn:
        assert conn.execute(
            "SELECT title,terms_applied,approval_status FROM omega_memory.edge_terms_docs"
        ).fetchone() == ("Terms needed for this test edge", ["T"], "PENDING")
        assert conn.execute(
            "SELECT target_kind,target_id,locator_payload->>'uri' FROM omega_memory.artifact_locators"
        ).fetchone() == ("edge_terms_doc", "DOC::test-edge", "https://example.invalid/test-witness")


def test_missing_edge_document_is_rejected_even_without_document_directory(tmp_path):
    from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_git_dag_sync import (
        _document_rows,
    )

    repo, _ = _source(tmp_path)
    path = "dag/v2/edges/00/edge.json"
    edge = json.loads((repo / path).read_text())
    edge["edge_terms_docs"] = ["DOC::missing"]
    _write(repo, path, edge)
    _git(repo, "add", "--", "dag")
    _git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
         "commit", "--no-gpg-sign", "-qm", "Missing test edge document")
    with committed_dag(repo) as projection, pytest.raises(ValueError, match="Missing edge terms"):
        list(_document_rows(projection))

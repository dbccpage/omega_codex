"""M2 tests for DAG v2 persistence, multi-store ports, 9 locators, >256 KB truncation, and 7-system taxonomy."""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import sqlite3
import tempfile
import unittest
from unittest.mock import patch
import urllib.error

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers.cli_memory import build_memory_parser
from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers.container import AtlasContainer
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import (
    HEAD_EXCERPT_BYTES,
    MAX_INLINE_BLOB_BYTES,
    DagNodeId,
    EdgeTermsDoc,
    EdgeTransitionV2,
    ExportSummary,
    GraphDbLocator,
    LocatorHealthStatus,
    ResultCard,
    SubjectClassification,
    SubjectEntry,
    VectorStoreLocator,
    parse_artifact_locator,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    evaluate_locator_health,
    parse_subject_taxonomy,
    truncate_oversized_blob,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.export_bundle_fs import (
    FileSystemExportBundleReader,
    FileSystemExportBundleWriter,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.graph_store_adapter import (
    PostgresGraphStoreAdapter,
    ShardedDagV2GraphAdapter,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.openai_adapter import UrllibOpenAIVectorStoreAdapter
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_memory_store import PostgresResearchMemoryStore
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.sqlite_memory_store import (
    SqliteResearchMemoryStore,
    init_db,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.vector_store_sync_adapter import VectorStoreSyncAdapter
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.build_memory_db import BuildMemoryDbUseCase
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.export_snapshot import ExportSnapshotUseCase
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.sync_vector_store import SyncVectorStoreUseCase

REPO_ROOT = Path(__file__).resolve().parents[5]
SCHEMA_SQL = Path(__file__).resolve().parents[1] / "supabase_research_memory_schema.sql"
VECTOR_WORKFLOW_PY = REPO_ROOT / "apps" / "codex_search" / "vector_store_workflow.py"


class _FakeMemStoreForSync:
    def get_active_embedding_hashes(self, previous: str, current: str | None = None):
        from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import Ok

        return Ok(
            (
                previous,
                current or "bbbb2222",
                {"sha_known_1"},
                [("sha_known_1", "chk:1"), ("sha_new_2", "chk:2")],
            )
        )


class DagV2PersistenceTests(unittest.TestCase):
    def test_all_nine_artifact_locators_and_health_statuses(self) -> None:
        sha = "a" * 64
        commit = "b" * 40
        samples = [
            {"kind": "local_disk", "role": "doc", "path": "dag/README.md", "content_sha256": sha},
            {"kind": "git_blob", "role": "blob", "repo": "omega_codex", "commit_sha": commit, "path": "dag/README.md"},
            {"kind": "lean_decl", "role": "proof", "module": "Foo.Bar", "file": "lean4/Foo.lean", "theorems": ["thm1"]},
            {"kind": "rust_check", "role": "check", "crate": "checks_g03", "target": "dag_v2_gate", "file": "code/rust/x.rs", "receipt_path": "rec.json"},
            {"kind": "vector_store", "role": "emb", "provider": "openai", "store_id": "vs_1", "file_id": "file_1", "embedding_text_sha256": sha},
            {"kind": "postgres_pgvector", "role": "pg", "dsn_alias": "primary", "schema": "omega_memory", "table": "claim_versions", "primary_key": "DER-01", "snapshot_revision": 1},
            {"kind": "graph_db", "role": "graph", "engine": "sharded_dag_v2", "node_uri": "dagv2://node/DER-01"},
            {"kind": "object_storage", "role": "cas", "provider": "vercel_blob", "bucket": "codex", "storage_key": f"blobs/{sha}", "content_sha256": sha, "byte_size": 300_000},
            {"kind": "external_uri", "role": "paper", "scheme": "arxiv", "uri": "https://arxiv.org/abs/2501.00001", "identifier": "2501.00001"},
        ]
        parsed = []
        for s in samples:
            res = parse_artifact_locator(s)
            self.assertTrue(res.is_ok, f"Failed parsing {s['kind']}: {res}")
            parsed.append(res.unwrap())
        self.assertEqual(len(parsed), 9)

        small = b"hello world"
        big = b"z" * (MAX_INLINE_BLOB_BYTES + 10)
        blobs = {
            "dag/README.md": small,
            "lean4/Foo.lean": big,
            "code/rust/x.rs": small,
            "rec.json": b"{}",
        }
        tracked = set(blobs)
        digest_fn = lambda p: hashlib.sha256(blobs[p]).hexdigest()
        read_fn = lambda p: blobs[p]

        # HASH_MISMATCH on local_disk
        h_mismatch, _ = evaluate_locator_health(parsed[0], tracked, {}, digest_fn, read_fn)
        self.assertEqual(h_mismatch, LocatorHealthStatus.HASH_MISMATCH)

        # PRESENT on matching local_disk
        good_local = parse_artifact_locator(
            {"kind": "local_disk", "role": "doc", "path": "dag/README.md", "content_sha256": digest_fn("dag/README.md")}
        ).unwrap()
        h_present, meta_present = evaluate_locator_health(good_local, tracked, {}, digest_fn, read_fn)
        self.assertEqual(h_present, LocatorHealthStatus.PRESENT)
        self.assertFalse(meta_present.is_truncated)

        # MISSING when path absent
        h_missing, _ = evaluate_locator_health(good_local, set(), {}, digest_fn, read_fn)
        self.assertEqual(h_missing, LocatorHealthStatus.MISSING)

        # TRUNCATED on >256KB file
        h_trunc, meta_trunc = evaluate_locator_health(parsed[2], tracked, {}, digest_fn, read_fn)
        self.assertEqual(h_trunc, LocatorHealthStatus.TRUNCATED)
        self.assertTrue(meta_trunc.is_truncated)
        self.assertTrue(meta_trunc.body_omitted)

        # UNVERIFIED_EXTERNAL on external_uri
        h_ext, _ = evaluate_locator_health(parsed[8], tracked, {}, digest_fn, read_fn)
        self.assertEqual(h_ext, LocatorHealthStatus.UNVERIFIED_EXTERNAL)

    def test_oversized_blob_truncation_utf8_safe_8kb_excerpt(self) -> None:
        # Fill past 256 KB with multi-byte UTF-8 characters so slice boundary hits mid-codepoint
        unit = "\u00e9" * 100 + "\n"
        raw = (unit * 3000).encode("utf-8")
        self.assertGreater(len(raw), MAX_INLINE_BLOB_BYTES)
        meta = truncate_oversized_blob(raw)
        self.assertTrue(meta.body_omitted)
        self.assertTrue(meta.is_truncated)
        self.assertIsNotNone(meta.head_excerpt)
        self.assertLessEqual(meta.head_excerpt_bytes, HEAD_EXCERPT_BYTES)
        self.assertEqual(meta.storage_key, f"blobs/{hashlib.sha256(raw).hexdigest()}")

    def test_dag_node_id_and_seven_subject_systems_pre_limit_search(self) -> None:
        for valid in ("DER-52", "SYS-01", "MED-104", "THE-07", "ENG_SYS-9"):
            self.assertTrue(DagNodeId.parse(valid).is_ok, valid)
        self.assertTrue(DagNodeId.parse("bad id").is_err)

        systems = [
            ("MSC2020", "68Q45", "automata", "Formal languages"),
            ("PhySH", "8d4c1c2a-1111-2222-3333-444455556666", "qft", "Quantum field theory"),
            ("PhilPapers", "epistemology", "epistemology", "Epistemology"),
            ("IEEE", "Control_Systems", "ctrl", "Control systems"),
            ("MeSH", "D004813", "epidemiology", "Epidemiology"),
            ("ATLA", "Systematic_Theology", "systheo", "Systematic Theology"),
            ("ACM_CCS", "10003752", "theory-comp", "Theory of computation"),
        ]
        for sys_name, code, key, label in systems:
            sc = SubjectClassification(
                topic_review="statement-reviewed",
                claim_role="theorem",
                role_basis="test",
                descriptive_slug=key,
                primary_subject=SubjectEntry(key=key, system=sys_name, code=code, label=label, role="primary"),
            )
            self.assertTrue(sc.matches_subject(sys_name))
            self.assertTrue(sc.matches_subject(f"{sys_name}:{code}"))
            self.assertTrue(sc.matches_subject(code))

        # Pre-LIMIT SQLite search test: 205 decoys in 03B rank ahead of 1 target in ATLA:Systematic_Theology
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "mem.sqlite3"
            store = SqliteResearchMemoryStore(db_path)
            conn = sqlite3.connect(str(db_path))
            init_db(conn)
            snap = "abcd1234"
            with conn:
                conn.execute("INSERT INTO snapshots VALUES (?, 'test', 206, 0, 0)", (snap,))
                for i in range(1, 206):
                    rid = f"DER-{1000 + i}"
                    card = {
                        "result_id": rid,
                        "code": rid,
                        "title": f"Logic decoy {i}",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_VERIFIED",
                        "effective_status": "ESTABLISHED",
                        "statement": "grace witness witness witness",
                        "holds_on": [],
                        "defines_terms": [],
                        "discharged_by": [],
                        "lean_theorems": [],
                        "rust_checks": [],
                        "subject_taxonomy": {
                            "topic_review": "statement-reviewed",
                            "claim_role": "theorem",
                            "descriptive_slug": f"decoy-{i}",
                            "primary_subject": {"key": "logic", "system": "MSC2020", "code": "03B", "label": "Logic", "role": "primary"},
                        },
                    }
                    raw_c = json.dumps(card)
                    conn.execute(
                        "INSERT INTO result_cards (snapshot_revision, result_id, code, title, bucket, status_detail, effective_status, statement, card_json, primary_subject_key, primary_subject_code, descriptive_slug) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                        (snap, rid, rid, card["title"], "DERIVED", "LEAN4_VERIFIED", "ESTABLISHED", card["statement"], raw_c, "logic", "03B", f"decoy-{i}"),
                    )
                    conn.execute(
                        "INSERT INTO fts_cards VALUES (?,?,?,?,?,?,?,?,?)",
                        (snap, rid, rid, card["title"], card["statement"], "", "", "", "03B logic"),
                    )
                target_card = {
                    "result_id": "THE-01",
                    "code": "THE-01",
                    "title": "Theological Witness Node",
                    "bucket": "OWED",
                    "status_detail": "OPEN_PROOF_OBLIGATION",
                    "effective_status": "OPEN",
                    "statement": "grace " + ("context " * 50),
                    "holds_on": [],
                    "defines_terms": [],
                    "discharged_by": [],
                    "lean_theorems": [],
                    "rust_checks": [],
                    "subject_taxonomy": {
                        "topic_review": "statement-reviewed",
                        "claim_role": "claim",
                        "descriptive_slug": "theological-grace",
                        "primary_subject": {
                            "key": "systematic-theology",
                            "system": "ATLA",
                            "code": "Systematic_Theology",
                            "label": "Systematic Theology",
                            "role": "primary",
                        },
                    },
                }
                conn.execute(
                    "INSERT INTO result_cards (snapshot_revision, result_id, code, title, bucket, status_detail, effective_status, statement, card_json, primary_subject_key, primary_subject_code, descriptive_slug) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                    (snap, "THE-01", "THE-01", target_card["title"], "OWED", "OPEN_PROOF_OBLIGATION", "OPEN", target_card["statement"], json.dumps(target_card), "systematic-theology", "Systematic_Theology", "theological-grace"),
                )
                conn.execute(
                    "INSERT INTO fts_cards VALUES (?,?,?,?,?,?,?,?,?)",
                    (snap, "THE-01", "THE-01", target_card["title"], target_card["statement"], "", "", "", "ATLA Systematic_Theology"),
                )
            conn.close()

            s_res = store.search("grace", limit=5, subject="ATLA:Systematic_Theology")
            self.assertTrue(s_res.is_ok)
            hits = s_res.unwrap()["result_card_hits"]
            self.assertEqual([h["result_id"] for h in hits], ["THE-01"])

    def test_export_and_build_db_with_dag_v2_and_extensions(self) -> None:
        snap = "1234abcd" * 5
        doc_sha = "c" * 64
        stmt_sha_1 = hashlib.sha256(b"S1").hexdigest()
        stmt_sha_2 = hashlib.sha256(b"S2").hexdigest()
        big_bytes = b"A" * (MAX_INLINE_BLOB_BYTES + 128)
        big_sha = hashlib.sha256(big_bytes).hexdigest()

        v1_dag = {
            "nodes": [
                {
                    "id": "DER-01",
                    "code": "DER-01",
                    "title": "Base Node",
                    "bucket": "DERIVED",
                    "status_detail": "LEAN4_VERIFIED",
                    "layer": "1_CORE",
                    "statement": "S1",
                    "holds_on": [],
                    "defines_terms": ["T1"],
                    "artifacts": {"doc_refs": ["dag/derivations/01/der_01.md"]},
                },
                {
                    "id": "DER-02",
                    "code": "DER-02",
                    "title": "Target Node",
                    "bucket": "DERIVED",
                    "status_detail": "LEAN4_VERIFIED",
                    "layer": "1_CORE",
                    "statement": "S2",
                    "holds_on": ["T1"],
                    "defines_terms": [],
                    "artifacts": {"doc_refs": ["dag/derivations/01/der_01.md"]},
                },
            ],
            "edges": [{"from": "DER-01", "to": "DER-02", "kind": "derives", "note": "step"}],
        }
        v2_edge = {
            "schema_version": "2.0.0",
            "edge_id": "EDGE::DER-01::derives::DER-02",
            "from_id": "DER-01",
            "to_id": "DER-02",
            "kind": "derives",
            "is_deductive": True,
            "terms_applied": ["T1"],
            "edge_terms_docs": ["DOC-01"],
            "gate_status": "APPROVED",
            "note": "step",
        }
        v2_doc = {
            "doc_id": "DOC-01",
            "title": "Terms Witness",
            "rule_ids": ["R1"],
            "terms_applied": ["T1"],
            "rationale": "DER-01 supplies T1 to DER-02.",
            "countermodels_and_excluded_scope": [],
            "witness_locators": [
                {"kind": "local_disk", "role": "evidence", "path": "dag/derivations/01/big.md", "content_sha256": big_sha}
            ],
            "approval_status": "APPROVED",
            "doc_sha256": doc_sha,
        }
        blobs: dict[str, bytes] = {
            "dag/derivation_dag.json": json.dumps(v1_dag).encode("utf-8"),
            "dag/v2/manifest.json": json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1}).encode("utf-8"),
            "dag/v2/nodes/00/der-01.json": json.dumps(
                {
                    "schema_version": "2.0.0",
                    "id": "DER-01",
                    "outgoing_edge_ids": ["EDGE::DER-01::derives::DER-02"],
                    "incoming_edge_ids": [],
                    "gate_status": "APPROVED",
                    "statement_sha256": stmt_sha_1,
                    "revision": 1,
                    "artifacts": [{"kind": "local_disk", "role": "doc", "path": "dag/derivations/01/der_01.md"}],
                }
            ).encode("utf-8"),
            "dag/v2/nodes/00/der-02.json": json.dumps(
                {
                    "schema_version": "2.0.0",
                    "id": "DER-02",
                    "outgoing_edge_ids": [],
                    "incoming_edge_ids": ["EDGE::DER-01::derives::DER-02"],
                    "gate_status": "APPROVED",
                    "statement_sha256": stmt_sha_2,
                    "revision": 1,
                    "artifacts": [],
                }
            ).encode("utf-8"),
            "dag/v2/edges/00/edge.json": json.dumps(v2_edge).encode("utf-8"),
            "dag/v2/terms_docs/00/doc-01.json": json.dumps(v2_doc).encode("utf-8"),
            "dag/v2/receipts/gates/der-02.json": json.dumps(
                {
                    "schema_version": "omega_codex.dag_v2_gate_receipt/1",
                    "target_id": "DER-02",
                    "target_kind": "node",
                    "status": "PASS",
                    "mode": "strict",
                    "checks": [],
                    "receipt_sha256": "d" * 64,
                    "evaluated_at_utc": "2026-11-25T00:00:00Z",
                }
            ).encode("utf-8"),
            "dag/taxonomy/subject_systems.json": json.dumps(
                [{"system": "ATLA", "domain": "Theology", "label": "ATLA", "cross_domain_default_edge": "motivates_bridge"}]
            ).encode("utf-8"),
            "dag/taxonomy/vocabulary.json": json.dumps([]).encode("utf-8"),
            "dag/taxonomy/vocabulary_extensions/theology_atla.json": json.dumps(
                [{"key": "sys-theo", "system": "ATLA", "code": "Systematic_Theology", "label": "Systematic Theology"}]
            ).encode("utf-8"),
            "dag/taxonomy/dag_subjects.tsv": b"dag_id\tprimary\tsecondary\ttopic_review\tclaim_role\tdescriptive_slug\nDER-02\tsys-theo\t\tstatement-reviewed\ttheorem\tsys-theo\n",
            "dag/derivations/01/der_01.md": b"# DER-01 Base Node\nStatement: S1.\n",
            "dag/derivations/01/big.md": big_bytes,
        }

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            exp_dir = tmp_path / "export"
            db_path = tmp_path / "mem.sqlite3"
            exporter = ExportSnapshotUseCase(git=None, writer=FileSystemExportBundleWriter())  # type: ignore[arg-type]
            exp_res = exporter.export_from_blobs(
                commit_sha=snap,
                blobs=blobs,
                read_blob=lambda p: blobs[p],
                out_dir=exp_dir,
            )
            self.assertTrue(exp_res.is_ok, exp_res)
            summary = exp_res.unwrap()
            self.assertEqual(summary["dag_schema_version"], "2.0.0")
            self.assertEqual(summary["v2_edge_count"], 1)
            self.assertIn("v2_sha256", summary)
            for kind_name in (
                "subject_systems",
                "edge_transitions",
                "edge_terms_docs",
                "artifact_locators",
                "gate_receipts",
                "storage_objects",
            ):
                self.assertIn(kind_name, summary["v2_sha256"], f"Missing v2_sha256 for {kind_name}")

            store = SqliteResearchMemoryStore(db_path)
            builder = BuildMemoryDbUseCase(FileSystemExportBundleReader(), store)
            build_res = builder.execute(exp_dir)
            self.assertTrue(build_res.is_ok, build_res)
            self.assertEqual(build_res.unwrap()["dag_v2_indexed"]["edges"], 1)
            self.assertEqual(build_res.unwrap()["dag_v2_indexed"]["terms_docs"], 1)

            edge_res = store.get_edge("EDGE::DER-01::derives::DER-02")
            self.assertTrue(edge_res.is_ok)
            edge_data = edge_res.unwrap()
            self.assertIsNotNone(edge_data)
            self.assertEqual(len(edge_data["edge_terms_docs"]), 1)

            loc_res = store.get_artifact_locators("DOC-01", target_kind="edge_terms_doc")
            self.assertTrue(loc_res.is_ok)
            locs = loc_res.unwrap()
            self.assertEqual(locs[0]["health_status"], "TRUNCATED")
            self.assertTrue(locs[0]["is_truncated"])
            self.assertTrue(locs[0]["body_omitted"])

            container = AtlasContainer(repo_root=REPO_ROOT, db_path=db_path)
            pkt_res = container.build_packet().execute("S2", token_budget=3000, subject="ATLA:Systematic_Theology")
            self.assertTrue(pkt_res.is_ok, pkt_res)
            self.assertGreaterEqual(len(pkt_res.unwrap().included_result_cards), 1)

            parser = build_memory_parser(default_db=db_path)
            args = parser.parse_args(["get-edge", "EDGE::DER-01::derives::DER-02"])
            self.assertEqual(args.cmd, "get-edge")

    def test_graph_and_vector_sync_adapters_and_workflow_regression(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            v2_dir = Path(tmp) / "dag_v2"
            g_adapter = ShardedDagV2GraphAdapter(v2_dir)
            doc = EdgeTermsDoc(
                doc_id="DOC-9",
                title="Proof witness",
                rule_ids=("R1",),
                terms_applied=("T1",),
                rationale="Valid link",
                countermodels_and_excluded_scope=(),
                witness_locators=(),
                approval_status="APPROVED",
                doc_sha256="e" * 64,
            )
            e_ded = EdgeTransitionV2(
                edge_id="EDGE::DER-01::derives::DER-02",
                from_id="DER-01",
                to_id="DER-02",
                kind="derives",
                is_deductive=True,
                terms_applied=("T1",),
                edge_terms_docs=(doc,),
                gate_status="APPROVED",
                note="ded",
            )
            e_mot = EdgeTransitionV2(
                edge_id="EDGE::DER-02::motivates_bridge::OWE-03",
                from_id="DER-02",
                to_id="OWE-03",
                kind="motivates_bridge",
                is_deductive=False,
                terms_applied=(),
                edge_terms_docs=(),
                gate_status="LEGACY_UNATTESTED",
                note="mot",
            )
            nodes = [
                {"id": "DER-01", "outgoing_edge_ids": [e_ded.edge_id], "incoming_edge_ids": []},
                {"id": "DER-02", "outgoing_edge_ids": [e_mot.edge_id], "incoming_edge_ids": [e_ded.edge_id]},
                {"id": "OWE-03", "outgoing_edge_ids": [], "incoming_edge_ids": [e_mot.edge_id]},
            ]
            up_res = g_adapter.upsert_subgraph("abcd1234", nodes, [e_ded, e_mot], [doc])
            self.assertTrue(up_res.is_ok)

            n_ded = g_adapter.query_neighborhood("DER-02", depth=1, include_non_deductive=False)
            self.assertTrue(n_ded.is_ok)
            self.assertEqual([e["edge_id"] for e in n_ded.unwrap()["edges"]], [e_ded.edge_id])

            n_all = g_adapter.query_neighborhood("DER-02", depth=1, include_non_deductive=True)
            self.assertEqual(len(n_all.unwrap()["edges"]), 2)

            loc_res = g_adapter.resolve_locator(
                GraphDbLocator(role="graph", engine="sharded_dag_v2", node_uri="dagv2://node/DER-02")
            )
            self.assertTrue(loc_res.is_ok)
            self.assertEqual(loc_res.unwrap()["node"]["id"], "DER-02")

            pg_graph = PostgresGraphStoreAdapter("")
            pg_fail = pg_graph.query_neighborhood("DER-02")
            self.assertTrue(pg_fail.is_err)
            self.assertEqual(pg_fail.unwrap_err().code, AtlasErrorCode.STORAGE_ERROR)

            vec_adapter = VectorStoreSyncAdapter(REPO_ROOT / "apps" / "codex_search" / "stores_config.json")
            sync_uc = SyncVectorStoreUseCase(_FakeMemStoreForSync(), vec_adapter)  # type: ignore[arg-type]
            plan = sync_uc.plan_from_snapshots("aaaa1111", "bbbb2222")
            self.assertTrue(plan.is_ok)
            self.assertEqual(plan.unwrap()["reused_count"], 1)
            self.assertEqual(plan.unwrap()["upload_count"], 1)

            guarded = vec_adapter.sync_batch("vs_6afe8c5b70008191b26eb42c46186f49", [], allow_remote=False)
            self.assertTrue(guarded.is_err)
            self.assertEqual(guarded.unwrap_err().code, AtlasErrorCode.ZERO_BUDGET_GUARD)

            vloc = vec_adapter.resolve_locator(
                VectorStoreLocator(
                    role="emb",
                    provider="openai",
                    store_id="vs_6afe8c5b70008191b26eb42c46186f49",
                    file_id="file_abc",
                ),
                allow_remote=False,
            )
            self.assertTrue(vloc.is_ok)
            self.assertTrue(vloc.unwrap()["resolved_locally"])

        # Verify skipped_existing_repo is initialized before loop in vector_store_workflow.py
        wf_src = VECTOR_WORKFLOW_PY.read_text(encoding="utf-8")
        self.assertIn("skipped_existing_repo = 0", wf_src)
        tree = ast.parse(wf_src)
        assigned = {
            node.targets[0].id
            for node in ast.walk(tree)
            if isinstance(node, ast.Assign)
            and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name)
        }
        self.assertIn("skipped_existing_repo", assigned)

    def test_supabase_schema_contains_dag_v2_tables_and_pr572_anchors(self) -> None:
        sql = SCHEMA_SQL.read_text(encoding="utf-8")
        for tbl in (
            "omega_memory.subject_systems",
            "omega_memory.edge_transitions",
            "omega_memory.edge_terms_docs",
            "omega_memory.artifact_locators",
            "omega_memory.gate_receipts",
        ):
            self.assertIn(f"CREATE TABLE IF NOT EXISTS {tbl}", sql)
            self.assertIn(f"ALTER TABLE {tbl} ENABLE ROW LEVEL SECURITY;", sql)
        self.assertIn("body_omitted BOOLEAN NOT NULL DEFAULT FALSE", sql)
        self.assertIn("is_truncated BOOLEAN NOT NULL DEFAULT FALSE", sql)
        self.assertIn("head_excerpt TEXT", sql)
        self.assertIn("outgoing_edge_ids TEXT[]", sql)
        self.assertIn("incoming_edge_ids TEXT[]", sql)
        self.assertIn("position('primary_subject_code' IN cur_fts_expr) = 0", sql)
        self.assertIn("ORDER BY s.created_at DESC, s.snapshot_seq DESC, s.snapshot_revision DESC", sql)
        self.assertIn("lower(cs.subject_system || ':' || cs.subject_code) = nd.val", sql)

    def test_v2_export_jsonl_sha256_tamper_detection_and_v1_compat(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            exp_dir = tmp_path / "export_v2"
            snap = "1234abcd" * 5
            blobs = {
                "dag/derivation_dag.json": json.dumps(
                    {
                        "nodes": [
                            {
                                "id": "DER-01",
                                "code": "DER-01",
                                "title": "Base Node",
                                "bucket": "DERIVED",
                                "status_detail": "LEAN4_VERIFIED",
                                "layer": "1_CORE",
                                "statement": "S1",
                                "holds_on": [],
                                "defines_terms": ["T1"],
                                "artifacts": {"doc_refs": ["dag/derivations/01/der_01.md"]},
                            }
                        ],
                        "edges": [],
                    }
                ).encode("utf-8"),
                "dag/v2/manifest.json": json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1}).encode("utf-8"),
                "dag/v2/nodes/00/der-01.json": json.dumps(
                    {"schema_version": "2.0.0", "id": "DER-01", "gate_status": "APPROVED", "revision": 1}
                ).encode("utf-8"),
                "dag/v2/edges/00/edge.json": json.dumps(
                    {
                        "schema_version": "2.0.0",
                        "edge_id": "EDGE::DER-01::derives::DER-01",
                        "from_id": "DER-01",
                        "to_id": "DER-01",
                        "kind": "derives",
                        "is_deductive": True,
                        "terms_applied": [],
                        "edge_terms_docs": [],
                        "gate_status": "APPROVED",
                        "note": "self",
                    }
                ).encode("utf-8"),
                "dag/v2/receipts/gates/der-01.json": json.dumps(
                    {
                        "schema_version": "omega_codex.dag_v2_gate_receipt/1",
                        "target_id": "DER-01",
                        "target_kind": "node",
                        "status": "PASS",
                        "mode": "strict",
                        "checks": [],
                        "receipt_sha256": "d" * 64,
                        "evaluated_at_utc": "2026-11-25T00:00:00Z",
                    }
                ).encode("utf-8"),
                "dag/derivations/01/der_01.md": b"# DER-01\nStatement: S1.\n",
            }
            exporter = ExportSnapshotUseCase(git=None, writer=FileSystemExportBundleWriter())  # type: ignore[arg-type]
            exp_res = exporter.export_from_blobs(
                commit_sha=snap,
                blobs=blobs,
                read_blob=lambda p: blobs[p],
                out_dir=exp_dir,
            )
            self.assertTrue(exp_res.is_ok, exp_res)
            reader = FileSystemExportBundleReader()
            self.assertTrue(reader.validate_bundle(exp_dir).is_ok)

            # 1. Mutate 1 byte in edge_transitions.jsonl -> EXPORT_DIGEST_MISMATCH
            edge_jsonl = exp_dir / "edge_transitions.jsonl"
            orig_bytes = edge_jsonl.read_bytes()
            edge_jsonl.write_bytes(orig_bytes[:-1] + b" ")
            tamper_res = reader.validate_bundle(exp_dir)
            self.assertTrue(tamper_res.is_err)
            self.assertEqual(tamper_res.unwrap_err().code, AtlasErrorCode.EXPORT_DIGEST_MISMATCH)
            build_tamper = BuildMemoryDbUseCase(reader, SqliteResearchMemoryStore(tmp_path / "m1.sqlite3")).execute(exp_dir)
            self.assertTrue(build_tamper.is_err)
            self.assertEqual(build_tamper.unwrap_err().code, AtlasErrorCode.EXPORT_DIGEST_MISMATCH)
            edge_jsonl.write_bytes(orig_bytes)

            # 2. Delete gate_receipts.jsonl declared in v2_sha256 -> MISSING_EXPORT_FILE
            receipt_jsonl = exp_dir / "gate_receipts.jsonl"
            receipt_bytes = receipt_jsonl.read_bytes()
            receipt_jsonl.unlink()
            missing_res = reader.validate_bundle(exp_dir)
            self.assertTrue(missing_res.is_err)
            self.assertEqual(missing_res.unwrap_err().code, AtlasErrorCode.MISSING_EXPORT_FILE)
            receipt_jsonl.write_bytes(receipt_bytes)

            # 3. Strip edge_transitions key from v2_sha256 while file remains on disk -> EXPORT_DIGEST_MISMATCH
            summary_path = exp_dir / "export_summary.json"
            summary_obj = json.loads(summary_path.read_text(encoding="utf-8"))
            summary_obj["v2_sha256"].pop("edge_transitions")
            summary_path.write_text(json.dumps(summary_obj), encoding="utf-8")
            unattested_res = reader.validate_bundle(exp_dir)
            self.assertTrue(unattested_res.is_err)
            self.assertEqual(unattested_res.unwrap_err().code, AtlasErrorCode.EXPORT_DIGEST_MISMATCH)

            # 4. V1 ExportSummary compatibility (no v2_sha256, no v2 JSONL files)
            v1_dir = tmp_path / "export_v1"
            v1_dir.mkdir(parents=True, exist_ok=True)
            v1_files = {
                "result_cards.jsonl": b"{}\n",
                "vertex_ai_sections.jsonl": b"{}\n",
                "vertex_ai_chunks.jsonl": b"{}\n",
                "vertex_ai_manifest.jsonl": b"{}\n",
            }
            for name, content in v1_files.items():
                (v1_dir / name).write_bytes(content)
            v1_summary = {
                "snapshot_revision": snap,
                "declared_input_scope": "v1_test",
                "total_result_cards": 1,
                "total_exported_sections": 1,
                "total_exported_chunks": 1,
                "manifest_rows": 1,
                "result_cards_jsonl_sha256": hashlib.sha256(v1_files["result_cards.jsonl"]).hexdigest(),
                "sections_jsonl_sha256": hashlib.sha256(v1_files["vertex_ai_sections.jsonl"]).hexdigest(),
                "chunks_jsonl_sha256": hashlib.sha256(v1_files["vertex_ai_chunks.jsonl"]).hexdigest(),
                "manifest_jsonl_sha256": hashlib.sha256(v1_files["vertex_ai_manifest.jsonl"]).hexdigest(),
            }
            (v1_dir / "export_summary.json").write_text(json.dumps(v1_summary), encoding="utf-8")
            v1_val = reader.validate_bundle(v1_dir)
            self.assertTrue(v1_val.is_ok, v1_val)
            self.assertEqual(v1_val.unwrap().summary.v2_sha256, {})

    def test_vector_store_sync_batch_fail_closed_and_urllib_upload_attach(self) -> None:
        class _FakeOpenAISyncPort:
            def __init__(self, result_override=None) -> None:
                self.calls: list[tuple[str, str, list[dict[str, object]]]] = []
                self._result_override = result_override

            def fetch_store_metadata(self, api_key: str, store_ids: list[str]):
                return [{"id": sid} for sid in store_ids]

            def search_stores(self, api_key: str, query: str, store_ids: list[str], max_num_results: int):
                return []

            def upload_and_attach_batch(self, api_key: str, store_id: str, items):
                self.calls.append((api_key, store_id, [dict(x) for x in items]))
                if self._result_override is not None:
                    return self._result_override
                file_ids = [f"file_{idx}" for idx in range(len(items))]
                return Ok(
                    {
                        "status": "SYNCED",
                        "store_id": store_id,
                        "batch_id": "vsfb_123",
                        "file_ids": file_ids,
                        "synced_count": len(file_ids),
                        "file_counts": {"completed": len(file_ids), "failed": 0},
                    }
                )

        cfg_path = REPO_ROOT / "apps" / "codex_search" / "stores_config.json"
        store_id = "vs_6afe8c5b70008191b26eb42c46186f49"
        valid_items = [
            {"upload_filename": "DER-01.md", "text": "# DER-01\nClaim text.", "attributes": {"claim_id": "DER-01"}}
        ]

        # 1. allow_remote=False -> ZERO_BUDGET_GUARD, zero port calls
        fake_port = _FakeOpenAISyncPort()
        adapter = VectorStoreSyncAdapter(cfg_path, fake_port)
        r1 = adapter.sync_batch(store_id, valid_items, allow_remote=False)
        self.assertTrue(r1.is_err)
        self.assertEqual(r1.unwrap_err().code, AtlasErrorCode.ZERO_BUDGET_GUARD)
        self.assertEqual(fake_port.calls, [])

        # 2. allow_remote=True without OPENAI_API_KEY -> ZERO_BUDGET_GUARD, zero port calls
        with patch.dict(os.environ, {"OPENAI_API_KEY": ""}, clear=False):
            r2 = adapter.sync_batch(store_id, valid_items, allow_remote=True)
        self.assertTrue(r2.is_err)
        self.assertEqual(r2.unwrap_err().code, AtlasErrorCode.ZERO_BUDGET_GUARD)
        self.assertEqual(fake_port.calls, [])

        # 3. allow_remote=True with openai_adapter=None -> ZERO_BUDGET_GUARD
        with patch.dict(os.environ, {"OPENAI_API_KEY": "sk-test-123"}, clear=False):
            r3 = VectorStoreSyncAdapter(cfg_path, None).sync_batch(store_id, valid_items, allow_remote=True)
            self.assertTrue(r3.is_err)
            self.assertEqual(r3.unwrap_err().code, AtlasErrorCode.ZERO_BUDGET_GUARD)

            # 4. Empty items or invalid item -> VALIDATION_ERROR, zero port calls
            r4a = adapter.sync_batch(store_id, [], allow_remote=True)
            self.assertTrue(r4a.is_err)
            self.assertEqual(r4a.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)
            r4b = adapter.sync_batch(store_id, [{"upload_filename": "x.md"}], allow_remote=True)
            self.assertTrue(r4b.is_err)
            self.assertEqual(r4b.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)
            self.assertEqual(fake_port.calls, [])

            # 5. Unknown store_id -> VALIDATION_ERROR, zero port calls
            r5 = adapter.sync_batch("vs_unknown_999", valid_items, allow_remote=True)
            self.assertTrue(r5.is_err)
            self.assertEqual(r5.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)
            self.assertEqual(fake_port.calls, [])

            # 6. Valid items + fake port -> Ok with exact batch_id, file_ids, synced_count
            r6 = adapter.sync_batch(store_id, valid_items, allow_remote=True)
            self.assertTrue(r6.is_ok, r6)
            payload = r6.unwrap()
            self.assertEqual(payload["status"], "SYNCED")
            self.assertEqual(payload["batch_id"], "vsfb_123")
            self.assertEqual(payload["file_ids"], ["file_0"])
            self.assertEqual(payload["synced_count"], 1)
            self.assertEqual(len(fake_port.calls), 1)
            self.assertEqual(fake_port.calls[0][2][0]["upload_filename"], "DER-01.md")
            self.assertEqual(fake_port.calls[0][2][0]["raw_bytes"], b"# DER-01\nClaim text.")
            self.assertEqual(fake_port.calls[0][2][0]["attributes"], {"claim_id": "DER-01"})

            # 7. Port Err propagation & count-mismatch refusal
            err_adapter = VectorStoreSyncAdapter(
                cfg_path,
                _FakeOpenAISyncPort(Err(Refusal(AtlasErrorCode.EXTERNAL_TOOL_FAILED, "remote batch failed"))),
            )
            r7a = err_adapter.sync_batch(store_id, valid_items, allow_remote=True)
            self.assertTrue(r7a.is_err)
            self.assertEqual(r7a.unwrap_err().code, AtlasErrorCode.EXTERNAL_TOOL_FAILED)

            mismatch_adapter = VectorStoreSyncAdapter(
                cfg_path,
                _FakeOpenAISyncPort(Ok({"status": "SYNCED", "batch_id": "b", "file_ids": [], "synced_count": 0})),
            )
            r7b = mismatch_adapter.sync_batch(store_id, valid_items, allow_remote=True)
            self.assertTrue(r7b.is_err)
            self.assertEqual(r7b.unwrap_err().code, AtlasErrorCode.EXTERNAL_TOOL_FAILED)

        # 8. UrllibOpenAIVectorStoreAdapter.upload_and_attach_batch with mocked urlopen
        seen_requests: list[tuple[str, str, bytes | None, str]] = []

        class _FakeResp:
            def __init__(self, body: dict[str, object]) -> None:
                self._raw = json.dumps(body).encode("utf-8")

            def read(self) -> bytes:
                return self._raw

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

        responses = [
            _FakeResp({"id": "file_u1"}),
            _FakeResp({"id": "vsfb_u1", "status": "in_progress", "file_counts": {"completed": 0, "failed": 0}}),
            _FakeResp({"id": "vsfb_u1", "status": "completed", "file_counts": {"completed": 1, "failed": 0}}),
        ]

        def _fake_urlopen(req, timeout=30):
            del timeout
            seen_requests.append((req.get_method(), req.full_url, req.data, req.get_header("Content-type") or ""))
            return responses.pop(0)

        urllib_adapter = UrllibOpenAIVectorStoreAdapter(poll_sleep=lambda _s: None, max_polls=3)
        with patch("urllib.request.urlopen", side_effect=_fake_urlopen):
            res_u = urllib_adapter.upload_and_attach_batch(
                "sk-test",
                store_id,
                [{"upload_filename": "note.md", "text": "hello", "attributes": {"k": "v"}}],
            )
        self.assertTrue(res_u.is_ok, res_u)
        self.assertEqual(res_u.unwrap()["batch_id"], "vsfb_u1")
        self.assertEqual(res_u.unwrap()["file_ids"], ["file_u1"])
        self.assertEqual(len(seen_requests), 3)
        self.assertEqual(seen_requests[0][0], "POST")
        self.assertTrue(seen_requests[0][1].endswith("/v1/files"))
        self.assertIn("multipart/form-data; boundary=", seen_requests[0][3])
        self.assertIn(b'filename="note.md"', seen_requests[0][2] or b"")
        self.assertTrue(seen_requests[1][1].endswith(f"/v1/vector_stores/{store_id}/file_batches"))
        self.assertEqual(seen_requests[2][0], "GET")

        # Empty file_counts: {} (missing "completed") must fail closed with EXTERNAL_TOOL_FAILED
        empty_counts_responses = [
            _FakeResp({"id": "file_u2"}),
            _FakeResp({"id": "vsfb_u2", "status": "completed", "file_counts": {}}),
        ]
        with patch("urllib.request.urlopen", side_effect=lambda req, timeout=30: empty_counts_responses.pop(0)):
            res_empty_counts = urllib_adapter.upload_and_attach_batch(
                "sk-test",
                store_id,
                [{"upload_filename": "note.md", "text": "hello"}],
            )
        self.assertTrue(res_empty_counts.is_err)
        self.assertEqual(res_empty_counts.unwrap_err().code, AtlasErrorCode.EXTERNAL_TOOL_FAILED)

        # HTTPError fail-closed handling
        http_err = urllib.error.HTTPError("https://api.openai.com/v1/files", 500, "err", {}, io.BytesIO(b"boom"))
        try:
            with patch("urllib.request.urlopen", side_effect=http_err):
                res_err = urllib_adapter.upload_and_attach_batch(
                    "sk-test",
                    store_id,
                    [{"upload_filename": "note.md", "text": "hello"}],
                )
            self.assertTrue(res_err.is_err)
            self.assertEqual(res_err.unwrap_err().code, AtlasErrorCode.EXTERNAL_TOOL_FAILED)
        finally:
            http_err.close()

    def test_postgres_memory_store_non_null_vector384_cosine_and_chunks(self) -> None:
        if importlib.util.find_spec("pgserver") is None or importlib.util.find_spec("psycopg") is None:
            self.skipTest("pgserver/psycopg not installed in this Python interpreter")
        import pgserver
        import psycopg

        def _vec(a: float, b: float) -> list[float]:
            return [a, b] + [0.0] * 382

        tmp_dir = Path(tempfile.mkdtemp(prefix="omega_pg_vec_"))
        try:
            with pgserver.get_server(tmp_dir) as server:
                uri = server.get_uri()
                schema_sql = SCHEMA_SQL.read_text(encoding="utf-8")
                with psycopg.connect(uri, autocommit=True) as conn:
                    conn.execute(schema_sql)

                store = PostgresResearchMemoryStore(uri)
                snap = "abcd1234" * 5
                cards: list[dict[str, object]] = []
                for i in range(1, 206):
                    rid = f"DER-{1000 + i}"
                    cards.append(
                        {
                            "result_id": rid,
                            "code": rid,
                            "title": f"Logic decoy {i}",
                            "bucket": "DERIVED",
                            "status_detail": "LEAN4_VERIFIED",
                            "effective_status": "ESTABLISHED",
                            "statement": "unrelated statement",
                            "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
                            "content_sha256": hashlib.sha256(rid.encode()).hexdigest(),
                            "embedding": _vec(0.99, 0.14),
                            "subject_taxonomy": {
                                "descriptive_slug": f"decoy-{i}",
                                "primary_subject": {
                                    "key": "logic",
                                    "system": "MSC2020",
                                    "code": "03B",
                                    "label": "Logic",
                                },
                            },
                        }
                    )
                for rid, emb, slug in (
                    ("DER-39", _vec(0.85, 0.52), "automata-primary"),
                    ("DER-206", _vec(0.45, 0.89), "automata-secondary"),
                ):
                    cards.append(
                        {
                            "result_id": rid,
                            "code": rid,
                            "title": f"Automata node {rid}",
                            "bucket": "DERIVED",
                            "status_detail": "LEAN4_VERIFIED",
                            "effective_status": "ESTABLISHED",
                            "statement": "finite state transition",
                            "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
                            "content_sha256": hashlib.sha256(rid.encode()).hexdigest(),
                            "embedding": emb,
                            "subject_taxonomy": {
                                "descriptive_slug": slug,
                                "primary_subject": {
                                    "key": "automata",
                                    "system": "MSC2020",
                                    "code": "68Q45",
                                    "label": "Formal languages and automata",
                                },
                            },
                        }
                    )
                chunks = [
                    {
                        "chunk_id": "chk-active-1",
                        "parent_section_id": "sec-1",
                        "doc_id": "doc-1",
                        "chunk_ordinal": 0,
                        "total_chunks_in_section": 1,
                        "source_path": "dag/derivations/a.md",
                        "source_blob_sha256": "a" * 64,
                        "source_category": "derivation",
                        "role": "canonical_derivation",
                        "edition": "active_codex",
                        "section_status": "ACTIVE",
                        "line_span": [1, 10],
                        "asserted_claims": ["DER-39"],
                        "mentioned_claims": [],
                        "holds_on": [],
                        "word_count": 5,
                        "embedding_text_sha256": "1" * 64,
                        "record_sha256": "2" * 64,
                        "text": "quantum automaton transition",
                        "embedding": _vec(0.85, 0.52),
                    },
                    {
                        "chunk_id": "chk-hist-1",
                        "parent_section_id": "sec-2",
                        "doc_id": "doc-2",
                        "chunk_ordinal": 0,
                        "total_chunks_in_section": 1,
                        "source_path": "dag/derivations/b.md",
                        "source_blob_sha256": "b" * 64,
                        "source_category": "derivation",
                        "role": "canonical_derivation",
                        "edition": "archive_snapshot",
                        "section_status": "HISTORICAL",
                        "line_span": [1, 10],
                        "asserted_claims": ["DER-206"],
                        "mentioned_claims": [],
                        "holds_on": [],
                        "word_count": 5,
                        "embedding_text_sha256": "3" * 64,
                        "record_sha256": "4" * 64,
                        "text": "archived automaton transition",
                        "embedding": _vec(0.45, 0.89),
                    },
                ]
                cards_jsonl = "".join(json.dumps(c) + "\n" for c in cards)
                chunks_jsonl = "".join(json.dumps(ck) + "\n" for ck in chunks)
                summary = ExportSummary.from_dict(
                    {
                        "snapshot_revision": snap,
                        "declared_input_scope": "pg_vec_test",
                        "total_result_cards": len(cards),
                        "total_exported_sections": 2,
                        "total_exported_chunks": len(chunks),
                        "manifest_rows": 1,
                        "result_cards_jsonl_sha256": hashlib.sha256(cards_jsonl.encode()).hexdigest(),
                        "sections_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                        "chunks_jsonl_sha256": hashlib.sha256(chunks_jsonl.encode()).hexdigest(),
                        "manifest_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                    }
                ).unwrap()

                from contextlib import nullcontext

                rep_res = store.replace_snapshot(
                    summary,
                    lambda: nullcontext(cards_jsonl.splitlines(keepends=True)),
                    lambda: nullcontext([]),
                    lambda: nullcontext(chunks_jsonl.splitlines(keepends=True)),
                    lambda: nullcontext([]),
                )
                self.assertTrue(rep_res.is_ok, rep_res)

                # Non-NULL vector(384) cosine ranking behind 205 closer decoys + zero lexical match
                vec_res = store.search(
                    "nonmatchinglexicaltoken",
                    limit=5,
                    subject="68Q45",
                    query_embedding=_vec(1.0, 0.0),
                )
                self.assertTrue(vec_res.is_ok, vec_res)
                vec_data = vec_res.unwrap()
                self.assertEqual([h["result_id"] for h in vec_data["result_card_hits"]], ["DER-39", "DER-206"])
                self.assertEqual([c["chunk_id"] for c in vec_data["chunk_hits"]], ["chk-active-1"])

                # include_historical=True surfaces archive_snapshot chunk
                hist_res = store.search(
                    "automaton",
                    limit=5,
                    subject="68Q45",
                    include_historical=True,
                    query_embedding=_vec(1.0, 0.0),
                )
                self.assertTrue(hist_res.is_ok, hist_res)
                self.assertEqual(
                    [c["chunk_id"] for c in hist_res.unwrap()["chunk_hits"]],
                    ["chk-active-1", "chk-hist-1"],
                )

                # exact_matches populated and subject-filtered
                ex_ok = store.search("DER-39", subject="68Q45")
                self.assertTrue(ex_ok.is_ok, ex_ok)
                self.assertEqual([m["result_card"]["result_id"] for m in ex_ok.unwrap()["exact_matches"]], ["DER-39"])
                ex_filtered = store.search("DER-39", subject="03B")
                self.assertTrue(ex_filtered.is_ok, ex_filtered)
                self.assertEqual(ex_filtered.unwrap()["exact_matches"], [])

                # Invalid embedding dimensions and bool elements fail closed with VALIDATION_ERROR
                bad_dim = store.search("x", query_embedding=[1.0, 2.0])
                self.assertTrue(bad_dim.is_err)
                self.assertEqual(bad_dim.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)

                bad_bool = store.search("x", query_embedding=[True] + [0.0] * 383)  # type: ignore[list-item]
                self.assertTrue(bad_bool.is_err)
                self.assertEqual(bad_bool.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)

                # Atomic rollback / pre-validation regression: replacing an existing 16-claim snapshot
                # with an invalid card OR chunk embedding must return Err(VALIDATION_ERROR) and leave
                # all 16 prior claim_versions intact.
                snap16 = "efef5678" * 5
                cards16: list[dict[str, object]] = []
                for idx16 in range(1, 17):
                    rid16 = f"DER-{2000 + idx16}"
                    cards16.append(
                        {
                            "result_id": rid16,
                            "code": rid16,
                            "title": f"Snapshot claim {idx16}",
                            "bucket": "DERIVED",
                            "status_detail": "LEAN4_VERIFIED",
                            "effective_status": "ESTABLISHED",
                            "statement": f"Statement {idx16}",
                            "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
                            "content_sha256": hashlib.sha256(rid16.encode()).hexdigest(),
                            "embedding": _vec(0.7, 0.7),
                        }
                    )
                cards16_jsonl = "".join(json.dumps(c) + "\n" for c in cards16)
                summary16 = ExportSummary.from_dict(
                    {
                        "snapshot_revision": snap16,
                        "declared_input_scope": "rollback_test",
                        "total_result_cards": len(cards16),
                        "total_exported_sections": 1,
                        "total_exported_chunks": 1,
                        "manifest_rows": 1,
                        "result_cards_jsonl_sha256": hashlib.sha256(cards16_jsonl.encode()).hexdigest(),
                        "sections_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                        "chunks_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                        "manifest_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
                    }
                ).unwrap()
                ok16 = store.replace_snapshot(
                    summary16,
                    lambda: nullcontext(cards16_jsonl.splitlines(keepends=True)),
                    lambda: nullcontext([]),
                    lambda: nullcontext([]),
                    lambda: nullcontext([]),
                )
                self.assertTrue(ok16.is_ok, ok16)
                self.assertEqual(ok16.unwrap()["result_cards_indexed"], 16)

                # Attempt replace_snapshot on the SAME snapshot_revision with invalid card embedding [1.0, 2.0]
                bad_cards = [dict(cards16[0], embedding=[1.0, 2.0])]
                bad_cards_jsonl = "".join(json.dumps(c) + "\n" for c in bad_cards)
                bad_card_res = store.replace_snapshot(
                    summary16,
                    lambda: nullcontext(bad_cards_jsonl.splitlines(keepends=True)),
                    lambda: nullcontext([]),
                    lambda: nullcontext([]),
                    lambda: nullcontext([]),
                )
                self.assertTrue(bad_card_res.is_err)
                self.assertEqual(bad_card_res.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)

                # Attempt replace_snapshot on the SAME snapshot_revision with invalid chunk embedding [1.0, 2.0]
                bad_chunks = [dict(chunks[0], embedding=[1.0, 2.0])]
                bad_chunks_jsonl = "".join(json.dumps(ck) + "\n" for ck in bad_chunks)
                bad_chunk_res = store.replace_snapshot(
                    summary16,
                    lambda: nullcontext(cards16_jsonl.splitlines(keepends=True)),
                    lambda: nullcontext([]),
                    lambda: nullcontext(bad_chunks_jsonl.splitlines(keepends=True)),
                    lambda: nullcontext([]),
                )
                self.assertTrue(bad_chunk_res.is_err)
                self.assertEqual(bad_chunk_res.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)

                with psycopg.connect(uri) as check_conn:
                    row_cnt = check_conn.execute(
                        "SELECT COUNT(*) FROM omega_memory.claim_versions WHERE claim_version = %s",
                        (snap16,),
                    ).fetchone()
                    self.assertIsNotNone(row_cnt)
                    self.assertEqual(int(row_cnt[0]), 16)
        finally:
            shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

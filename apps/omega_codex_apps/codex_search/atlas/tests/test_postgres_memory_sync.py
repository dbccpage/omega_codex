"""Tests for Clean-Architecture PostgreSQL sync, 384-d claim embeddings, HNSW search, and recursive graph queries."""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest.mock import MagicMock, patch

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import build_memory_parser
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Ok
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    CLAIM_EMBEDDING_DIM,
    build_result_cards,
    compute_claim_content_sha256,
    format_claim_embedding_text,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.export_bundle_fs import (
    FileSystemExportBundleReader,
    file_sha256,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_memory_sync import (
    PsycopgPostgresMemorySync,
    _extract_term_rows,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases import SyncPostgresUseCase

REPO_ROOT = Path(__file__).resolve().parents[5]


def _has_pgserver_and_psycopg() -> bool:
    return importlib.util.find_spec("pgserver") is not None and importlib.util.find_spec("psycopg") is not None


class _DeterministicTestEmbedder:
    model_name = "test-deterministic-384"

    def __init__(self, dimensions: int = CLAIM_EMBEDDING_DIM, model_name: str | None = None) -> None:
        self.dimensions = dimensions
        if model_name is not None:
            self.model_name = model_name
        self.calls: list[list[str]] = []

    def embed_texts(self, texts: list[str]) -> Ok[list[list[float]]]:
        self.calls.append(list(texts))
        dim = self.dimensions
        vectors: list[list[float]] = []
        for idx, text in enumerate(texts):
            vec = [0.0] * dim
            if "Quotient" in text:
                vec[0] = 0.95
                vec[1] = 0.25
            elif "Decoy" in text:
                vec[0] = 0.1
                vec[1] = 0.98
            else:
                vec[0] = 0.6
                vec[1] = 0.6
            if dim > 2:
                vec[2] = float(idx + 1) * 0.01
            vectors.append(vec)
        return Ok(vectors)


def _sample_cards(rev: str) -> list[dict[str, Any]]:
    # Place consumer card before supplier card to verify two-pass term resolution
    # using the real supplier-list `holds_on_definitions` contract from `build_result_cards`.
    return [
        {
            "result_id": "DER-39",
            "snapshot_revision": rev,
            "claim_version": rev,
            "code": "DER-39",
            "title": "Quotient Readout Merge",
            "layer": "4_WDP",
            "bucket": "DERIVED",
            "status_detail": "LEAN4_AND_RUST_VERIFIED",
            "effective_status": "ESTABLISHED",
            "tripartite_classification": "PERFECTED",
            "human_reviewed": True,
            "statement": "Quotient readout equivalence yields canonical factor.",
            "holds_on": ["term_carrier", "term_shared"],
            "holds_on_definitions": {
                "term_carrier": [
                    {
                        "supplier_id": "OWE-01",
                        "title": "Total Carrier",
                        "status_detail": "OPEN_PROOF_OBLIGATION",
                        "statement": "Finite observable relation space.",
                    }
                ],
                "term_shared": [
                    {
                        "supplier_id": "OWE-01",
                        "title": "Shared Constraint",
                        "status_detail": "OPEN",
                        "statement": "First supplier statement.",
                    },
                    {
                        "supplier_id": "DER-999",
                        "title": "Shared Constraint",
                        "status_detail": "ESTABLISHED",
                        "statement": "Second supplier statement.",
                    },
                ],
            },
            "defines_terms": [],
            "discharged_by": [],
            "lean_module": "WitnessedDifference.Quotient",
            "lean_file": "lean4/WitnessedDifference/Quotient.lean",
            "lean_theorems": ["quotient_merge"],
            "lean_receipt": "lean4/receipts/quotient.json",
            "rust_checks": ["code/rust/checks/quotient.rs"],
            "doc_refs": ["dag/derivations/04_wdp/der_39.md"],
            "source_spans": [
                {
                    "kind": "dag_statement",
                    "source_path": "dag/derivations/04_wdp/der_39.md",
                    "source_blob_sha256": "deadbeef" * 8,
                    "line_span": [14, 29],
                }
            ],
            "verification_types": ["formally_checked", "numerically_tested"],
            "evidence_state": {"lean_receipt_verified": True, "rust_current_receipt": True},
            "receipt_binding_scope": "TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY",
            "counterexamples_and_excluded_scope": ["countermodel: non-total action"],
            "inference_steps": [
                {
                    "step_id": "step:DER-39:primary",
                    "conclusion_id": "DER-39",
                    "conclusion_version": rev,
                    "method": "lean4_constructive_derivation",
                    "grouping_origin": "declared_derivation",
                    "applicable_terms": ["term_carrier"],
                    "verification_type": "formally_checked",
                    "evidence_receipt": "lean4/receipts/quotient.json",
                    "jointly_required_premises": [
                        {
                            "premise_id": "OWE-01",
                            "premise_version": rev,
                            "edge_kind": "supplies_terms",
                            "is_jointly_required": True,
                            "note": "Supplies carrier terms",
                        }
                    ],
                }
            ],
            "motivation_links": [],
            "subject_taxonomy": {
                "topic_review": "reviewed",
                "claim_role": "theorem",
                "role_basis": "explicit",
                "descriptive_slug": "quotient-readout-merge",
                "primary_subject": {
                    "key": "68Q45",
                    "system": "MSC2020",
                    "code": "68Q45",
                    "label": "Formal languages and automata",
                    "role": "primary",
                },
                "secondary_subjects": [],
            },
        },
        {
            "result_id": "OWE-01",
            "snapshot_revision": rev,
            "claim_version": rev,
            "code": "OWE-01",
            "title": "Total Carrier Definition",
            "layer": "1_LOGIC",
            "bucket": "OBLIGATION",
            "status_detail": "OPEN_PROOF_OBLIGATION",
            "effective_status": "OPEN",
            "tripartite_classification": "OPEN",
            "statement": "Baseline carrier obligation.",
            "holds_on": ["term_carrier"],
            "holds_on_definitions": {},
            "defines_terms": ["term_carrier", "term_shared"],
            "discharged_by": ["DER-39"],
            "lean_module": None,
            "lean_file": None,
            "lean_theorems": [],
            "lean_receipt": None,
            "rust_checks": [],
            "doc_refs": ["dag/derivations/01_logic/owe_01.md"],
            "source_spans": [],
            "verification_types": [],
            "evidence_state": {"lean_receipt_verified": False},
            "receipt_binding_scope": "NONE",
            "counterexamples_and_excluded_scope": [],
            "inference_steps": [],
            "motivation_links": [],
            "subject_taxonomy": {
                "topic_review": "reviewed",
                "claim_role": "definition",
                "role_basis": "explicit",
                "descriptive_slug": "total-carrier",
                "primary_subject": {
                    "key": "03B",
                    "system": "MSC2020",
                    "code": "03B",
                    "label": "General logic",
                    "role": "primary",
                },
                "secondary_subjects": [],
            },
        },
        {
            "result_id": "DER-999",
            "snapshot_revision": rev,
            "claim_version": rev,
            "code": "DER-999",
            "title": "Decoy Topic Claim",
            "layer": "2_CATEGORIES",
            "bucket": "DERIVED",
            "status_detail": "DERIVED",
            "effective_status": "ESTABLISHED",
            "tripartite_classification": "PERFECTED",
            "statement": "Unrelated decoy statement.",
            "holds_on": [],
            "holds_on_definitions": {},
            "defines_terms": ["term_shared"],
            "discharged_by": [],
            "lean_module": None,
            "lean_file": None,
            "lean_theorems": [],
            "lean_receipt": None,
            "rust_checks": [],
            "doc_refs": [],
            "source_spans": [],
            "verification_types": [],
            "evidence_state": {},
            "receipt_binding_scope": "NONE",
            "counterexamples_and_excluded_scope": [],
            "inference_steps": [
                {
                    "step_id": "step:DER-999:primary",
                    "conclusion_id": "DER-999",
                    "conclusion_version": rev,
                    "method": "stated_derivation",
                    "grouping_origin": "declared_derivation",
                    "applicable_terms": [],
                    "verification_type": "reported_by_source",
                    "evidence_receipt": None,
                    "jointly_required_premises": [
                        {
                            "premise_id": "DER-39",
                            "premise_version": rev,
                            "edge_kind": "derives",
                            "is_jointly_required": True,
                            "note": "Depends on DER-39",
                        }
                    ],
                }
            ],
            "motivation_links": [],
            "subject_taxonomy": {
                "topic_review": "reviewed",
                "claim_role": "corollary",
                "role_basis": "explicit",
                "descriptive_slug": "decoy-topic",
                "primary_subject": {
                    "key": "03B",
                    "system": "MSC2020",
                    "code": "03B",
                    "label": "General logic",
                    "role": "primary",
                },
                "secondary_subjects": [],
            },
        },
    ]


def _write_validated_bundle(
    bundle_dir: Path,
    rev: str,
    *,
    cards: list[dict[str, Any]] | None = None,
    chunks: list[dict[str, Any]] | None = None,
) -> None:
    resolved_cards = cards if cards is not None else _sample_cards(rev)
    resolved_chunks = chunks or []
    cards_path = bundle_dir / "result_cards.jsonl"
    sections_path = bundle_dir / "vertex_ai_sections.jsonl"
    chunks_path = bundle_dir / "vertex_ai_chunks.jsonl"
    manifest_path = bundle_dir / "vertex_ai_manifest.jsonl"

    cards_path.write_text("".join(json.dumps(c) + "\n" for c in resolved_cards), encoding="utf-8")
    sections_path.write_text("", encoding="utf-8")
    chunks_path.write_text("".join(json.dumps(ck) + "\n" for ck in resolved_chunks), encoding="utf-8")
    manifest_path.write_text("", encoding="utf-8")

    summary = {
        "snapshot_revision": rev,
        "declared_input_scope": "unit_test_bundle",
        "manifest_rows": 0,
        "total_exported_sections": 0,
        "total_exported_chunks": len(resolved_chunks),
        "total_result_cards": len(resolved_cards),
        "sections_jsonl_sha256": file_sha256(sections_path),
        "chunks_jsonl_sha256": file_sha256(chunks_path),
        "result_cards_jsonl_sha256": file_sha256(cards_path),
        "manifest_jsonl_sha256": file_sha256(manifest_path),
    }
    (bundle_dir / "export_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


class PostgresMemorySyncTests(unittest.TestCase):
    def test_claim_embedding_text_and_sha256_are_deterministic(self) -> None:
        card = _sample_cards("a" * 40)[0]
        t1 = format_claim_embedding_text(card)
        t2 = format_claim_embedding_text(dict(card))
        self.assertEqual(t1, t2)
        self.assertIn("DER-39", t1)
        self.assertIn("68Q45", t1)
        self.assertEqual(compute_claim_content_sha256(card), compute_claim_content_sha256(card))

    def test_sync_use_case_reuses_cached_embeddings_and_rejects_wrong_dimension(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            bundle_dir = Path(tmp_dir)
            rev = "a" * 40
            _write_validated_bundle(bundle_dir, rev)
            reader = FileSystemExportBundleReader()
            cards = _sample_cards(rev)
            cached_hash = compute_claim_content_sha256(cards[1])

            mock_pg = MagicMock()
            mock_pg.apply_schema.return_value = Ok(None)
            mock_pg.get_existing_claim_embedding_models.return_value = Ok(["test-deterministic-384"])
            mock_pg.fetch_cached_claim_embeddings.return_value = Ok({cached_hash: [0.25] * CLAIM_EMBEDDING_DIM})
            mock_pg.sync_snapshot.return_value = Ok({"status": "OK", "counts": {"claim_versions": 3}})

            embedder = _DeterministicTestEmbedder()
            res = SyncPostgresUseCase(reader, mock_pg, embedder).execute(bundle_dir)
            self.assertTrue(res.is_ok, res)
            payload = res.unwrap()
            self.assertEqual(payload["embeddings_reused_claims"], 1)
            self.assertEqual(payload["embeddings_computed_unique"], 2)
            self.assertEqual(payload["embedding_model"], "test-deterministic-384")
            self.assertEqual(len(embedder.calls[0]), 2)
            mock_pg.fetch_cached_claim_embeddings.assert_called_once()
            self.assertEqual(
                mock_pg.fetch_cached_claim_embeddings.call_args.kwargs.get("embedding_model"),
                "test-deterministic-384",
            )

            bad_embedder = _DeterministicTestEmbedder(dimensions=128)
            bad_res = SyncPostgresUseCase(reader, mock_pg, bad_embedder).execute(bundle_dir)
            self.assertTrue(bad_res.is_err)
            self.assertIn("384", bad_res.unwrap_err().message)

    def test_sync_use_case_rejects_model_mismatch_and_isolates_cache_by_model(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            bundle_dir = Path(tmp_dir)
            rev = "b" * 40
            _write_validated_bundle(bundle_dir, rev)
            reader = FileSystemExportBundleReader()
            cards = _sample_cards(rev)
            cached_hash = compute_claim_content_sha256(cards[0])

            class _FakePgSync:
                def __init__(self) -> None:
                    self.stored: dict[tuple[str, str], list[float]] = {
                        (cached_hash, "model-A"): [0.11] * CLAIM_EMBEDDING_DIM
                    }
                    self.last_synced_model: str | None = None

                def apply_schema(self) -> Ok[None]:
                    return Ok(None)

                def get_existing_claim_embedding_models(self) -> Ok[list[str]]:
                    return Ok(sorted({m for _, m in self.stored}))

                def fetch_cached_claim_embeddings(
                    self, content_hashes: list[str], embedding_model: str
                ) -> Ok[dict[str, list[float]]]:
                    return Ok(
                        {
                            h: vec
                            for (h, m), vec in self.stored.items()
                            if m == embedding_model and h in content_hashes
                        }
                    )

                def sync_snapshot(
                    self,
                    summary: Any,
                    cards: list[dict[str, Any]],
                    content_hashes_by_claim_id: dict[str, str],
                    embeddings_by_claim_id: dict[str, list[float]],
                    embedding_model: str | None = None,
                    chunks: list[dict[str, Any]] | None = None,
                    include_chunks: bool = False,
                ) -> Ok[dict[str, Any]]:
                    self.last_synced_model = embedding_model
                    return Ok({"status": "OK", "counts": {"claim_versions": len(cards)}})

            fake_pg = _FakePgSync()
            embed_b = _DeterministicTestEmbedder(model_name="model-B")

            refused = SyncPostgresUseCase(reader, fake_pg, embed_b).execute(bundle_dir)
            self.assertTrue(refused.is_err)
            self.assertEqual(refused.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)
            self.assertEqual(len(embed_b.calls), 0)

            switched = SyncPostgresUseCase(reader, fake_pg, embed_b).execute(
                bundle_dir,
                allow_model_switch=True,
            )
            self.assertTrue(switched.is_ok, switched)
            receipt = switched.unwrap()
            self.assertEqual(receipt["embedding_model"], "model-B")
            self.assertEqual(receipt["embeddings_reused_claims"], 0)
            self.assertEqual(receipt["embeddings_computed_unique"], 3)
            self.assertEqual(fake_pg.last_synced_model, "model-B")
            self.assertEqual(len(embed_b.calls[0]), 3)

    def test_build_result_cards_real_exporter_roundtrip_contract(self) -> None:
        rev = "c" * 40
        nodes = [
            {
                "id": "DER-39",
                "code": "DER-39",
                "title": "Consumer Card",
                "layer": "4_WDP",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_AND_RUST_VERIFIED",
                "effective_status": "ESTABLISHED",
                "statement": "Consumer statement.",
                "holds_on": ["term_carrier"],
                "defines_terms": [],
                "discharged_by": [],
                "artifacts": {"lean_module": None, "lean_file": None, "lean_theorems": [], "lean_receipt": None, "rust_checks": [], "doc_refs": []},
                "motivates": [],
            },
            {
                "id": "OWE-01",
                "code": "OWE-01",
                "title": "Total Carrier Real Title",
                "layer": "1_LOGIC",
                "bucket": "OBLIGATION",
                "status_detail": "OPEN_PROOF_OBLIGATION",
                "effective_status": "OPEN",
                "statement": "Supplier statement text.",
                "holds_on": [],
                "defines_terms": ["term_carrier"],
                "discharged_by": ["DER-39"],
                "artifacts": {"lean_module": None, "lean_file": None, "lean_theorems": [], "lean_receipt": None, "rust_checks": [], "doc_refs": []},
                "motivates": [],
            },
        ]
        node_map = {n["id"]: n for n in nodes}
        default_ev_state = {
            "verification_types": [],
            "lean_receipt": None,
            "gated_receipts": [],
            "lean_receipt_verified": False,
            "rust_check_registered": False,
            "rust_execution_recorded": False,
            "rust_current_receipt": False,
            "automated_tripartite_classification": "UNCLASSIFIED",
            "human_reviewed": False,
            "human_review_record": None,
            "gated_execution_summary": "NONE",
            "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
        }
        card_objs = build_result_cards(
            dag={"nodes": nodes},
            nodes_by_id=node_map,
            audit_by_id={},
            in_edges={},
            out_edges={},
            term_definitions={"term_carrier": ["OWE-01"]},
            evidence_state_by_id={
                "DER-39": dict(default_ev_state),
                "OWE-01": dict(default_ev_state),
            },
            commit_sha=rev,
            source_spans={
                "DER-39": [
                    (
                        ("dag/derivations/04_wdp/der_39.md", 10),
                        {
                            "kind": "dag_statement",
                            "source_path": "dag/derivations/04_wdp/der_39.md",
                            "source_blob_sha256": "deadbeef" * 8,
                            "line_span": [10, 22],
                        },
                    )
                ]
            },
        )
        cards = [c.to_dict() for c in card_objs]
        consumer = next(c for c in cards if c["result_id"] == "DER-39")
        self.assertIsInstance(consumer["holds_on_definitions"]["term_carrier"], list)
        self.assertEqual(consumer["holds_on_definitions"]["term_carrier"][0]["supplier_id"], "OWE-01")
        self.assertEqual(consumer["source_spans"][0]["line_span"], [10, 22])

        term_rows = _extract_term_rows(cards, rev)
        self.assertEqual(term_rows["term_carrier"][2], "OWE-01")
        self.assertEqual(term_rows["term_carrier"][3], "Total Carrier Real Title")
        self.assertEqual(term_rows["term_carrier"][4], "Supplier statement text.")

    def test_cli_parser_accepts_sync_postgres_flags(self) -> None:
        parser = build_memory_parser()
        args = parser.parse_args(
            ["sync-postgres", "--embedding-provider", "openai", "--allow-model-switch", "--include-chunks", "--no-apply-schema"]
        )
        self.assertEqual(args.cmd, "sync-postgres")
        self.assertEqual(args.embedding_provider, "openai")
        self.assertTrue(args.allow_model_switch)
        self.assertTrue(args.include_chunks)
        self.assertTrue(args.no_apply_schema)

    def test_live_pgserver_sync_cache_reuse_hnsw_search_and_recursive_graph(self) -> None:
        if not _has_pgserver_and_psycopg():
            uv_bin = shutil.which("uv")
            if uv_bin is None:
                self.skipTest("Neither pgserver/psycopg nor uv is installed on this host")
            cmd = [
                uv_bin,
                "run",
                "--offline",
                "--python",
                "3.12",
                "--with",
                "pgserver",
                "--with",
                "psycopg[binary]",
                "python",
                "-m",
                "unittest",
                "omega_engine_applications.omega_codex_apps.codex_search.atlas.tests.test_postgres_memory_sync",
                "-v",
            ]
            proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False)
            if proc.returncode != 0:
                cmd_online = [arg for arg in cmd if arg != "--offline"]
                proc = subprocess.run(cmd_online, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
            self.assertIn("OK", proc.stderr + proc.stdout)
            return

        import pgserver
        import psycopg

        with tempfile.TemporaryDirectory(prefix="omega_pg_sync_unit_") as tmp_dir:
            tmp_path = Path(tmp_dir)
            pg_dir = tmp_path / "pgdata"
            bundle1 = tmp_path / "bundle1"
            bundle2 = tmp_path / "bundle2"
            bundle1.mkdir()
            bundle2.mkdir()
            rev1 = "1" * 40
            rev2 = "2" * 40
            sample_chunk = {
                "chunk_id": "chk:der39:1",
                "snapshot_revision": rev1,
                "parent_section_id": "sec:der39",
                "doc_id": "doc:der39",
                "chunk_ordinal": 1,
                "total_chunks_in_section": 1,
                "is_continuation": False,
                "continuation_of_chunk": None,
                "source_path": "dag/derivations/04_wdp/der_39.md",
                "source_blob_sha256": "deadbeef" * 8,
                "source_category": "derivation",
                "role": "theorem",
                "edition": "active",
                "section_status": "ESTABLISHED",
                "line_span": [1, 20],
                "asserted_claims": ["DER-39"],
                "mentioned_claims": ["OWE-01"],
                "holds_on": ["term_carrier"],
                "word_count": 12,
                "embedding_model_version": "none_lexical_only",
                "embedding_text_sha256": "cafebabe" * 8,
                "record_sha256": "feedface" * 8,
                "raw_body": "Quotient readout merge body.",
                "text": "Quotient readout merge body.",
            }
            _write_validated_bundle(bundle1, rev1, chunks=[sample_chunk])
            _write_validated_bundle(bundle2, rev2)

            with pgserver.get_server(pg_dir) as server:
                uri = server.get_uri()
                reader = FileSystemExportBundleReader()
                pg_sync = PsycopgPostgresMemorySync(uri)
                embedder = _DeterministicTestEmbedder()
                uc = SyncPostgresUseCase(reader, pg_sync, embedder)

                res1 = uc.execute(bundle1, apply_schema=True, include_chunks=True)
                self.assertTrue(res1.is_ok, res1)
                r1 = res1.unwrap()
                self.assertEqual(r1["counts"]["claim_versions"], 3)
                self.assertEqual(r1["counts"]["retrieval_chunks"], 1)
                self.assertEqual(r1["embedding_model"], "test-deterministic-384")
                self.assertEqual(r1["embeddings_computed_unique"], 3)
                self.assertEqual(r1["embeddings_reused_claims"], 0)

                # Seed user-authored research_notes and verification_runs, then repeat-sync rev1 WITHOUT chunks
                with psycopg.connect(uri, autocommit=True) as conn:
                    conn.execute(
                        """
                        INSERT INTO omega_memory.research_notes (
                            note_id, claim_id, claim_version, note_kind, body, author_or_source
                        ) VALUES ('note-1', 'DER-39', %s, 'review', 'Preserve this note.', 'jeremy')
                        """,
                        (rev1,),
                    )
                    conn.execute(
                        """
                        INSERT INTO omega_memory.verification_runs (
                            run_id, claim_id, claim_version, verification_type, verification_mode,
                            toolchain, receipt_path, receipt_sha256, receipt_binding_scope, status, recorded_commit
                        ) VALUES (
                            'run-1', 'DER-39', %s, 'formally_checked', 'VERIFIED',
                            'lean4', 'lean4/receipts/quotient.json', 'abc123',
                            'TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY', 'PASS', %s
                        )
                        """,
                        (rev1, rev1),
                    )

                repeat_res = uc.execute(bundle1, apply_schema=False, include_chunks=False)
                self.assertTrue(repeat_res.is_ok, repeat_res)
                rr = repeat_res.unwrap()
                self.assertEqual(rr["embeddings_computed_unique"], 0)
                self.assertEqual(rr["embeddings_reused_claims"], 3)

                with psycopg.connect(uri, autocommit=True) as conn:
                    notes_count = conn.execute(
                        "SELECT COUNT(*) FROM omega_memory.research_notes WHERE note_id = 'note-1' AND claim_version = %s",
                        (rev1,),
                    ).fetchone()[0]
                    runs_count = conn.execute(
                        "SELECT COUNT(*) FROM omega_memory.verification_runs WHERE run_id = 'run-1' AND claim_version = %s",
                        (rev1,),
                    ).fetchone()[0]
                    chunks_count = conn.execute(
                        "SELECT COUNT(*) FROM omega_memory.retrieval_chunks WHERE snapshot_revision = %s",
                        (rev1,),
                    ).fetchone()[0]
                    snap_total_chunks = conn.execute(
                        "SELECT total_chunks FROM omega_memory.snapshots WHERE snapshot_revision = %s",
                        (rev1,),
                    ).fetchone()[0]
                    self.assertEqual(notes_count, 1)
                    self.assertEqual(runs_count, 1)
                    self.assertEqual(chunks_count, 1)
                    self.assertEqual(snap_total_chunks, 1)

                    term_row = conn.execute(
                        """
                        SELECT defining_claim_id, title, definition_statement, scope_notes
                          FROM omega_memory.term_versions
                         WHERE term_version = %s AND term_id = 'term_carrier'
                        """,
                        (rev1,),
                    ).fetchone()
                    self.assertEqual(
                        term_row[:3],
                        ("OWE-01", "Total Carrier", "Finite observable relation space."),
                    )
                    shared_term_row = conn.execute(
                        """
                        SELECT defining_claim_id, scope_notes
                          FROM omega_memory.term_versions
                         WHERE term_version = %s AND term_id = 'term_shared'
                        """,
                        (rev1,),
                    ).fetchone()
                    self.assertIn("DER-999", shared_term_row[1])
                    self.assertIn("OWE-01", shared_term_row[1])

                    span_row = conn.execute(
                        """
                        SELECT source_path, source_blob_sha256, line_start, line_end, evidence_role
                          FROM omega_memory.evidence_links
                         WHERE claim_version = %s AND claim_id = 'DER-39' AND evidence_role = 'dag_statement'
                        """,
                        (rev1,),
                    ).fetchone()
                    self.assertEqual(
                        span_row,
                        ("dag/derivations/04_wdp/der_39.md", "deadbeef" * 8, 14, 29, "dag_statement"),
                    )

                    expected_schema_bytes = int(
                        conn.execute(
                            """
                            SELECT COALESCE(SUM(pg_total_relation_size(c.oid)), 0)
                              FROM pg_class c
                              JOIN pg_namespace n ON n.oid = c.relnamespace
                             WHERE n.nspname = 'omega_memory' AND c.relkind IN ('r', 'p', 'm')
                            """
                        ).fetchone()[0]
                    )
                    inflated_schema_bytes = int(
                        conn.execute(
                            """
                            SELECT COALESCE(SUM(pg_total_relation_size(c.oid)), 0)
                              FROM pg_class c
                              JOIN pg_namespace n ON n.oid = c.relnamespace
                             WHERE n.nspname = 'omega_memory' AND c.relkind IN ('r', 't', 'i', 'm')
                            """
                        ).fetchone()[0]
                    )
                    self.assertEqual(rr["omega_memory_schema_bytes"], expected_schema_bytes)
                    self.assertLess(rr["omega_memory_schema_bytes"], inflated_schema_bytes)

                # Refuse syncing rev2 with a different model unless allow_model_switch=True
                alt_embedder = _DeterministicTestEmbedder(model_name="alt-model-384")
                uc_alt = SyncPostgresUseCase(reader, pg_sync, alt_embedder)
                refused_alt = uc_alt.execute(bundle2, apply_schema=False)
                self.assertTrue(refused_alt.is_err)
                self.assertEqual(refused_alt.unwrap_err().code, AtlasErrorCode.VALIDATION_ERROR)

                # Sync second snapshot with same model -> 100% cache reuse, 0 new embeds
                res2 = uc.execute(bundle2, apply_schema=False)
                self.assertTrue(res2.is_ok, res2)
                r2 = res2.unwrap()
                self.assertEqual(r2["embeddings_computed_unique"], 0)
                self.assertEqual(r2["embeddings_reused_claims"], 3)

                qvec = [0.95, 0.25] + [0.0] * (CLAIM_EMBEDDING_DIM - 2)
                qvec_lit = "[" + ",".join(str(x) for x in qvec) + "]"
                with psycopg.connect(uri, autocommit=True) as conn:
                    vec_hits = conn.execute(
                        "SELECT claim_id, primary_subject_code FROM omega_memory.hybrid_search_claims_filtered('nonmatchingtoken', %s::vector, NULL, '68Q45', 5, 60)",
                        (qvec_lit,),
                    ).fetchall()
                    self.assertEqual(vec_hits, [("DER-39", "68Q45")])

                    with conn.transaction():
                        conn.execute("SET LOCAL enable_seqscan = off")
                        plan_json = json.dumps(
                            conn.execute(
                                "EXPLAIN (FORMAT JSON) SELECT claim_id FROM omega_memory.claim_versions WHERE embedding IS NOT NULL ORDER BY embedding <=> %s::vector LIMIT 3",
                                (qvec_lit,),
                            ).fetchone()[0]
                        )
                        self.assertIn("idx_claim_versions_emb_hnsw", plan_json)

                    cone_rows = conn.execute(
                        """
                        WITH RECURSIVE cone AS (
                            SELECT sp.premise_claim_id AS claim_id, sp.edge_kind, 1 AS depth,
                                   ARRAY[s.conclusion_claim_id, sp.premise_claim_id] AS path
                              FROM omega_memory.inference_steps s
                              JOIN omega_memory.step_premises sp
                                ON sp.step_id = s.step_id AND sp.conclusion_version = s.conclusion_version
                             WHERE s.conclusion_version = %s AND s.conclusion_claim_id = 'DER-999'
                            UNION ALL
                            SELECT sp.premise_claim_id, sp.edge_kind, c.depth + 1, c.path || sp.premise_claim_id
                              FROM cone c
                              JOIN omega_memory.inference_steps s
                                ON s.conclusion_version = %s AND s.conclusion_claim_id = c.claim_id
                              JOIN omega_memory.step_premises sp
                                ON sp.step_id = s.step_id AND sp.conclusion_version = s.conclusion_version
                             WHERE c.depth < 4 AND NOT (sp.premise_claim_id = ANY(c.path))
                        )
                        SELECT claim_id, edge_kind, depth FROM cone ORDER BY depth, claim_id
                        """,
                        (rev2, rev2),
                    ).fetchall()
                    self.assertEqual(cone_rows, [("DER-39", "derives", 1), ("OWE-01", "supplies_terms", 2)])

                # PR #576 Round-2 P2-2 regression: refresh with embedder=None & include_chunks=False
                # reports retained DB embedding/chunk state distinctly from zero per-run inputs.
                uc_no_emb = SyncPostgresUseCase(reader, pg_sync, embedder=None)
                refresh_no_emb = uc_no_emb.execute(bundle1, apply_schema=False, include_chunks=False)
                self.assertTrue(refresh_no_emb.is_ok, refresh_no_emb)
                r_no_emb = refresh_no_emb.unwrap()
                self.assertEqual(r_no_emb["requested_embedding_model"], "none")
                self.assertEqual(r_no_emb["requested_embedding_dimensions"], 0)
                self.assertEqual(r_no_emb["embeddings_supplied_claims"], 0)
                self.assertEqual(r_no_emb["counts"]["retrieval_chunks_uploaded"], 0)
                self.assertEqual(r_no_emb["embedding_model"], "test-deterministic-384")
                self.assertEqual(r_no_emb["embedding_dimensions"], 384)
                self.assertEqual(r_no_emb["claims_with_embeddings"], 3)
                self.assertEqual(r_no_emb["counts"]["retrieval_chunks"], 1)
                self.assertEqual(
                    r_no_emb["stored_snapshot_state"],
                    {
                        "claims_with_embeddings": 3,
                        "embedding_models": ["test-deterministic-384"],
                        "embedding_dimensions": 384,
                        "retrieval_chunks": 1,
                    },
                )

                # PR #576 Round-2 P2-1 regression: changing canonical text hash with no replacement
                # vector must clear stale embeddings/model instead of pairing old vectors with new hashes.
                def _bumped_hash(card: dict[str, Any]) -> str:
                    return compute_claim_content_sha256({**card, "statement": f"{card.get('statement', '')}\n[v2]"})

                with patch(
                    "omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.sync_postgres.compute_claim_content_sha256",
                    side_effect=_bumped_hash,
                ):
                    cleared_res = uc_no_emb.execute(bundle1, apply_schema=False, include_chunks=False)
                    self.assertTrue(cleared_res.is_ok, cleared_res)
                    c_receipt = cleared_res.unwrap()
                    self.assertEqual(c_receipt["claims_with_embeddings"], 0)
                    self.assertEqual(c_receipt["embedding_model"], "none")
                    self.assertEqual(c_receipt["embedding_dimensions"], 0)

                    with psycopg.connect(uri, autocommit=True) as conn:
                        non_null_after_change = conn.execute(
                            """
                            SELECT COUNT(*)
                              FROM omega_memory.claim_versions
                             WHERE claim_version = %s
                               AND (embedding IS NOT NULL OR embedding_model IS NOT NULL)
                            """,
                            (rev1,),
                        ).fetchone()[0]
                        self.assertEqual(non_null_after_change, 0)

                    embedder.calls.clear()
                    miss_res = uc.execute(bundle1, apply_schema=False, include_chunks=False)
                    self.assertTrue(miss_res.is_ok, miss_res)
                    m_receipt = miss_res.unwrap()
                    self.assertEqual(m_receipt["embeddings_reused_claims"], 0)
                    self.assertEqual(m_receipt["embeddings_computed_unique"], 3)
                    self.assertEqual(len(embedder.calls), 1)
                    self.assertEqual(len(embedder.calls[0]), 3)

                # Verify explicit allow_model_switch=True recomputes instead of reusing test-deterministic-384
                switched_res = uc_alt.execute(bundle2, apply_schema=False, allow_model_switch=True)
                self.assertTrue(switched_res.is_ok, switched_res)
                sr = switched_res.unwrap()
                self.assertEqual(sr["embedding_model"], "alt-model-384")
                self.assertEqual(sr["embeddings_reused_claims"], 0)
                self.assertEqual(sr["embeddings_computed_unique"], 3)
                with psycopg.connect(uri, autocommit=True) as conn:
                    models_by_rev = dict(
                        conn.execute(
                            """
                            SELECT DISTINCT claim_version, embedding_model
                              FROM omega_memory.claim_versions
                             ORDER BY claim_version
                            """
                        ).fetchall()
                    )
                    self.assertEqual(
                        models_by_rev,
                        {rev1: "test-deterministic-384", rev2: "alt-model-384"},
                    )


if __name__ == "__main__":
    unittest.main()

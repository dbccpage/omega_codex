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
from unittest.mock import MagicMock

from apps.codex_search.atlas.controllers import build_memory_parser
from apps.codex_search.atlas.domain.rop import Ok
from apps.codex_search.atlas.domain.services import (
    CLAIM_EMBEDDING_DIM,
    compute_claim_content_sha256,
    format_claim_embedding_text,
)
from apps.codex_search.atlas.infrastructure.export_bundle_fs import (
    FileSystemExportBundleReader,
    file_sha256,
)
from apps.codex_search.atlas.infrastructure.postgres_memory_sync import (
    PsycopgPostgresMemorySync,
)
from apps.codex_search.atlas.use_cases import SyncPostgresUseCase

REPO_ROOT = Path(__file__).resolve().parents[4]


def _has_pgserver_and_psycopg() -> bool:
    return importlib.util.find_spec("pgserver") is not None and importlib.util.find_spec("psycopg") is not None


class _DeterministicTestEmbedder:
    model_name = "test-deterministic-384"

    def __init__(self, dimensions: int = CLAIM_EMBEDDING_DIM) -> None:
        self.dimensions = dimensions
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
    return [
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
            "holds_on_definitions": {
                "term_carrier": {
                    "title": "Total Carrier",
                    "statement": "Finite observable relation space.",
                    "defined_by": "OWE-01",
                }
            },
            "defines_terms": ["term_carrier"],
            "discharged_by": ["DER-39"],
            "lean_module": None,
            "lean_file": None,
            "lean_theorems": [],
            "lean_receipt": None,
            "rust_checks": [],
            "doc_refs": ["dag/derivations/01_logic/owe_01.md"],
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
            "holds_on": ["term_carrier"],
            "holds_on_definitions": {},
            "defines_terms": [],
            "discharged_by": [],
            "lean_module": "WitnessedDifference.Quotient",
            "lean_file": "lean4/WitnessedDifference/Quotient.lean",
            "lean_theorems": ["quotient_merge"],
            "lean_receipt": "lean4/receipts/quotient.json",
            "rust_checks": ["code/rust/checks/quotient.rs"],
            "doc_refs": ["dag/derivations/04_wdp/der_39.md"],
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
            "defines_terms": [],
            "discharged_by": [],
            "lean_module": None,
            "lean_file": None,
            "lean_theorems": [],
            "lean_receipt": None,
            "rust_checks": [],
            "doc_refs": [],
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


def _write_validated_bundle(bundle_dir: Path, rev: str) -> None:
    cards = _sample_cards(rev)
    cards_path = bundle_dir / "result_cards.jsonl"
    sections_path = bundle_dir / "vertex_ai_sections.jsonl"
    chunks_path = bundle_dir / "vertex_ai_chunks.jsonl"
    manifest_path = bundle_dir / "vertex_ai_manifest.jsonl"

    cards_path.write_text("".join(json.dumps(c) + "\n" for c in cards), encoding="utf-8")
    sections_path.write_text("", encoding="utf-8")
    chunks_path.write_text("", encoding="utf-8")
    manifest_path.write_text("", encoding="utf-8")

    summary = {
        "snapshot_revision": rev,
        "declared_input_scope": "unit_test_bundle",
        "manifest_rows": 0,
        "total_exported_sections": 0,
        "total_exported_chunks": 0,
        "total_result_cards": len(cards),
        "sections_jsonl_sha256": file_sha256(sections_path),
        "chunks_jsonl_sha256": file_sha256(chunks_path),
        "result_cards_jsonl_sha256": file_sha256(cards_path),
        "manifest_jsonl_sha256": file_sha256(manifest_path),
    }
    (bundle_dir / "export_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


class PostgresMemorySyncTests(unittest.TestCase):
    def test_claim_embedding_text_and_sha256_are_deterministic(self) -> None:
        card = _sample_cards("a" * 40)[1]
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
            cached_hash = compute_claim_content_sha256(cards[0])

            mock_pg = MagicMock()
            mock_pg.apply_schema.return_value = Ok(None)
            mock_pg.fetch_cached_claim_embeddings.return_value = Ok({cached_hash: [0.25] * CLAIM_EMBEDDING_DIM})
            mock_pg.sync_snapshot.return_value = Ok({"status": "OK", "counts": {"claim_versions": 3}})

            embedder = _DeterministicTestEmbedder()
            res = SyncPostgresUseCase(reader, mock_pg, embedder).execute(bundle_dir)
            self.assertTrue(res.is_ok, res)
            payload = res.unwrap()
            self.assertEqual(payload["embeddings_reused_claims"], 1)
            self.assertEqual(payload["embeddings_computed_unique"], 2)
            self.assertEqual(len(embedder.calls[0]), 2)

            bad_embedder = _DeterministicTestEmbedder(dimensions=128)
            bad_res = SyncPostgresUseCase(reader, mock_pg, bad_embedder).execute(bundle_dir)
            self.assertTrue(bad_res.is_err)
            self.assertIn("384", bad_res.unwrap_err().message)

    def test_cli_parser_accepts_sync_postgres_flags(self) -> None:
        parser = build_memory_parser()
        args = parser.parse_args(["sync-postgres", "--embedding-provider", "openai", "--include-chunks", "--no-apply-schema"])
        self.assertEqual(args.cmd, "sync-postgres")
        self.assertEqual(args.embedding_provider, "openai")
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
                "apps.codex_search.atlas.tests.test_postgres_memory_sync",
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
            _write_validated_bundle(bundle1, rev1)
            _write_validated_bundle(bundle2, rev2)

            with pgserver.get_server(pg_dir) as server:
                uri = server.get_uri()
                reader = FileSystemExportBundleReader()
                pg_sync = PsycopgPostgresMemorySync(uri)
                embedder = _DeterministicTestEmbedder()
                uc = SyncPostgresUseCase(reader, pg_sync, embedder)

                res1 = uc.execute(bundle1, apply_schema=True)
                self.assertTrue(res1.is_ok, res1)
                r1 = res1.unwrap()
                self.assertEqual(r1["counts"]["claim_versions"], 3)
                self.assertEqual(r1["embeddings_computed_unique"], 3)
                self.assertEqual(r1["embeddings_reused_claims"], 0)

                # Sync second snapshot with identical claim texts -> 100% cache reuse, 0 new embeds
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


if __name__ == "__main__":
    unittest.main()

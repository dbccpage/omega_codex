"""Tests for the deterministic v1 -> v2 DAG migrator."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import migrate_v1_to_v2 as mig


class TestMigrateV1ToV2(unittest.TestCase):
    def test_fs_stem_sanitizes_colons_and_caps_length(self) -> None:
        edge_id = "EDGE::DER-44992::motivates_bridge::OWE-11004"
        stem = mig.fs_stem(edge_id)
        self.assertEqual(stem, "edge__der-44992__motivates_bridge__owe-11004")
        self.assertNotIn(":", stem)
        self.assertRegex(stem, r"^[a-z0-9_-]+$")
        self.assertLessEqual(len(f"dag/v2/{mig.edge_rel_path(edge_id)}"), 101)

        long_id = "EDGE::" + ("VERY_LONG_DOMAIN_NODE_" * 4) + "::derives::TARGET-999"
        long_stem = mig.fs_stem(long_id)
        self.assertLessEqual(len(long_stem), 80)
        self.assertRegex(long_stem, r"^[a-z0-9_-]+$")

    def test_compute_doc_sha256_excludes_approval_fields(self) -> None:
        base_doc = {
            "doc_id": "DOC-1",
            "title": "Test Doc",
            "rule_ids": ["R1"],
            "terms_applied": ["T1"],
            "rationale": "Exact step.",
            "countermodels_and_excluded_scope": ["None outside declared finite carrier."],
            "witness_locators": [
                {"kind": "local_disk", "role": "witness", "path": "lean4/Test.lean"}
            ],
            "approval_status": "PENDING",
            "reviewer_ref": "alice",
        }
        h1 = mig.compute_doc_sha256(base_doc)
        approved_doc = dict(base_doc, approval_status="APPROVED", reviewer_ref="bob", doc_sha256=h1)
        h2 = mig.compute_doc_sha256(approved_doc)
        self.assertEqual(h1, h2)
        changed = dict(base_doc, rationale="Different rationale.")
        self.assertNotEqual(h1, mig.compute_doc_sha256(changed))

    def test_synthetic_v1_migration_is_lossless_and_deterministic(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean4").mkdir()
            (root / "lean4/Core.lean").write_text("theorem t1 : True := trivial\n", encoding="utf-8", newline="\n")
            (root / "lean4/Sec.lean").write_text("-- secondary\n", encoding="utf-8", newline="\n")
            (root / "code/rust/src/checks/checks_g03/tests").mkdir(parents=True)
            (root / "code/rust/src/checks/checks_g03/tests/test_ex.rs").write_text("// ok\n", encoding="utf-8", newline="\n")
            (root / "code/rust/src/ex.rs").write_text("// mod\n", encoding="utf-8", newline="\n")
            (root / "code/rust/src/diag.rs").write_text("// diag\n", encoding="utf-8", newline="\n")
            (root / "agda").mkdir()
            (root / "agda/Ex.agda").write_text("-- agda\n", encoding="utf-8", newline="\n")
            (root / "docs").mkdir()
            (root / "docs/note.md").write_text("# note\n", encoding="utf-8", newline="\n")
            (root / "dag/derivations").mkdir(parents=True)
            (root / "dag/derivations/lean_rec.json").write_text('{"verified": true}\n', encoding="utf-8", newline="\n")
            (root / "dag/derivations/rust_rec.json").write_text(
                json.dumps(
                    {
                        "schema": "omega_codex.test_rust_verification/1",
                        "exit_status": 0,
                        "tests": {"passed": ["t_ex"], "failed": 0, "ignored": 0},
                        "file_sha256": {
                            "code/rust/src/ex.rs": mig.sha256_text("// mod\n"),
                            "code/rust/src/checks/checks_g03/tests/test_ex.rs": mig.sha256_text("// ok\n"),
                        },
                    }
                ),
                encoding="utf-8",
                newline="\n",
            )

            tax_dir = root / "dag/taxonomy"
            tax_dir.mkdir(parents=True)
            (tax_dir / "vocabulary.json").write_text(
                json.dumps([{"key": "logic", "system": "MSC2020", "code": "03B", "label": "Logic", "url": "https://msc2020.org", "title_pattern": "logic"}]),
                encoding="utf-8",
            )
            stmt_der = "Derived claim."
            stmt_owe = "Owed term claim."
            stmt_tfq = "TFQ claim."
            (tax_dir / "reviews.json").write_text(
                json.dumps([
                    {
                        "dag_id": "DER-01",
                        "code": "C-DER-01",
                        "statement_sha256": mig.sha256_text(stmt_der),
                        "primary": "logic",
                        "secondary": [],
                        "role": "theorem",
                        "slug": "derived-claim",
                        "rationale": "Logic theorem.",
                    },
                    {
                        "dag_id": "OWE-01",
                        "code": "C-OWE-01",
                        "statement_sha256": mig.sha256_text(stmt_owe),
                        "primary": "",
                        "secondary": [],
                        "role": "catalogue-record",
                        "slug": "owed-term",
                        "rationale": "Host term.",
                    },
                ]),
                encoding="utf-8",
            )
            (tax_dir / "inherited_discharges.json").write_text("[]", encoding="utf-8")

            v1 = {
                "schema_version": "1.0.0",
                "title": "Test DAG",
                "description": "Test description.",
                "review_checkpoints": [],
                "lean_inventory": [{"module": "Core", "source": "lean4/Core.lean", "receipt": "dag/derivations/lean_rec.json", "theorems_checked": 1}],
                "terms_catalog": {"T_HOST": "OWE-01"},
                "buckets": {"DERIVED": {"count": 2}, "OWED": {"count": 1}, "IMAGINED": {"count": 0}},
                "claim_hygiene_scope": {
                    "supports": "s",
                    "does_not_support": "d",
                    "narrowest_defensible_claim": "n",
                    "next_test_needed": "t",
                },
                "source_graphs": {"tfqm": {"nodes": []}},
                "nodes": [
                    {
                        "id": "OWE-01",
                        "code": "C-OWE-01",
                        "title": "Owed term",
                        "statement": stmt_owe,
                        "bucket": "OWED",
                        "status_detail": "SUPPLIED_HOST_TERMS",
                        "layer": "0_HOST",
                        "holds_on": ["T_HOST"],
                        "defines_terms": ["T_HOST"],
                        "research_map_refs": ["N00"],
                        "artifacts": {
                            "lean_file": None,
                            "lean_module": None,
                            "receipt_json": None,
                            "lean_theorems": [],
                            "rust_checks": [],
                            "doc_refs": ["docs/note.md"],
                            "agda_files": ["agda/Ex.agda"],
                        },
                    },
                    {
                        "id": "DER-01",
                        "code": "C-DER-01",
                        "title": "Derived",
                        "statement": stmt_der,
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_AND_RUST_VERIFIED",
                        "layer": "1_CORE",
                        "holds_on": ["T_HOST"],
                        "defines_terms": [],
                        "research_map_refs": ["N01"],
                        "artifacts": {
                            "lean_file": "lean4/Core.lean",
                            "lean_files": ["lean4/Sec.lean"],
                            "lean_module": "Core",
                            "receipt_json": "dag/derivations/lean_rec.json",
                            "lean_theorems": ["t1"],
                            "rust_checks": ["code/rust/src/checks/checks_g03/tests/test_ex.rs"],
                            "rust_modules": ["code/rust/src/ex.rs"],
                            "rust_receipt_json": "dag/derivations/rust_rec.json",
                            "rust_correspondence": "See https://zenodo.org/records/12345",
                            "doc_refs": ["docs/note.md"],
                        },
                    },
                    {
                        "id": "TFQ-01",
                        "code": "C-TFQ-01",
                        "uuid": "u-1",
                        "stage": "01_test",
                        "claim_type": "SOURCE_RECORD",
                        "parents": ["DER-01"],
                        "children": [],
                        "lean_module": "Core",
                        "lean_theorems": ["t1", "extra_t2"],
                        "rust_module": "code/rust/src/ex.rs",
                        "title": "TFQ",
                        "statement": stmt_tfq,
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_VERIFIED",
                        "layer": "1_CORE",
                        "holds_on": ["T_HOST"],
                        "research_map_refs": ["N02"],
                        "artifacts": {
                            "lean_file": "lean4/Core.lean",
                            "lean_module": "Core",
                            "receipt_json": "dag/derivations/lean_rec.json",
                            "lean_theorems": ["t1"],
                            "rust_checks": [],
                            "rust_diagnostics": ["code/rust/src/diag.rs#bad_fn (counterexample)"],
                            "doc_refs": [],
                        },
                    },
                ],
                "edges": [
                    {"from": "OWE-01", "to": "DER-01", "kind": "supplies_terms", "note": "Supplies host term."},
                    {"from": "DER-01", "to": "TFQ-01", "kind": "motivates_bridge", "note": "Motivates TFQ."},
                ],
            }
            v1_path = root / "dag/derivation_dag.json"
            v1_path.write_text(json.dumps(v1), encoding="utf-8")

            out1 = root / "dag/v2_a"
            out2 = root / "dag/v2_b"
            r1 = mig.migrate_v1_to_v2(v1_path=v1_path, taxonomy_dir=tax_dir, out_dir=out1, repo_root=root)
            r2 = mig.migrate_v1_to_v2(v1_path=v1_path, taxonomy_dir=tax_dir, out_dir=out2, repo_root=root)

            self.assertEqual(r1["manifest_sha256"], r2["manifest_sha256"])
            self.assertEqual(r1["counts"]["nodes"], 3)
            self.assertEqual(r1["counts"]["edges"], 2)

            der_node = json.loads((out1 / mig.node_rel_path("DER-01")).read_text(encoding="utf-8"))
            self.assertEqual(der_node["gate_status"], "APPROVED")
            self.assertEqual(der_node["taxonomy_review"]["reviewed_statement_sha256"], mig.sha256_text(stmt_der))
            self.assertEqual(der_node["outgoing_edge_ids"], ["EDGE::DER-01::motivates_bridge::TFQ-01"])
            self.assertEqual(der_node["incoming_edge_ids"], ["EDGE::OWE-01::supplies_terms::DER-01"])
            kinds = {loc["kind"] for loc in der_node["artifacts"]}
            self.assertEqual(kinds, {"lean_decl", "local_disk", "rust_check", "external_uri"})

            tfq_node = json.loads((out1 / mig.node_rel_path("TFQ-01")).read_text(encoding="utf-8"))
            self.assertEqual(tfq_node["legacy_source_record"]["extra_lean_theorems"], ["t1", "extra_t2"])
            self.assertEqual(tfq_node["legacy_source_record"]["primary_rust_module"], "code/rust/src/ex.rs")

            e1 = json.loads((out1 / mig.edge_rel_path("EDGE::OWE-01::supplies_terms::DER-01")).read_text(encoding="utf-8"))
            self.assertEqual(e1["gate_status"], "LEGACY_UNATTESTED")
            self.assertEqual(e1["edge_terms_docs"], [])
            self.assertTrue(e1["is_deductive"])
            self.assertEqual(e1["terms_applied"], ["T_HOST"])

            e2 = json.loads((out1 / mig.edge_rel_path("EDGE::DER-01::motivates_bridge::TFQ-01")).read_text(encoding="utf-8"))
            self.assertFalse(e2["is_deductive"])

    def test_unattested_rust_check_migrates_as_legacy_unattested(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean4").mkdir()
            (root / "lean4/Core.lean").write_text("theorem t1 : True := trivial\n", encoding="utf-8")
            (root / "code/rust/src/checks/checks_g03/tests").mkdir(parents=True)
            (root / "code/rust/src/checks/checks_g03/tests/test_ex.rs").write_text("// ok\n", encoding="utf-8")
            (root / "dag/derivations").mkdir(parents=True)
            (root / "dag/derivations/lean_rec.json").write_text('{"verified": true}\n', encoding="utf-8")
            tax_dir = root / "dag/taxonomy"
            tax_dir.mkdir(parents=True)
            (tax_dir / "vocabulary.json").write_text("[]", encoding="utf-8")
            (tax_dir / "reviews.json").write_text("[]", encoding="utf-8")
            (tax_dir / "inherited_discharges.json").write_text("[]", encoding="utf-8")
            v1 = {
                "schema_version": "1.0.0",
                "title": "Test",
                "description": "Test",
                "lean_inventory": [],
                "terms_catalog": {"T_HOST": "OWE-01"},
                "buckets": {"DERIVED": {"count": 1}, "OWED": {"count": 1}, "IMAGINED": {"count": 0}},
                "claim_hygiene_scope": {
                    "supports": "s",
                    "does_not_support": "d",
                    "narrowest_defensible_claim": "n",
                    "next_test_needed": "t",
                },
                "nodes": [
                    {
                        "id": "OWE-01",
                        "code": "C-OWE-01",
                        "title": "Host",
                        "statement": "Host.",
                        "bucket": "OWED",
                        "status_detail": "SUPPLIED_HOST_TERMS",
                        "layer": "0_HOST",
                        "holds_on": ["T_HOST"],
                        "defines_terms": ["T_HOST"],
                        "artifacts": {},
                    },
                    {
                        "id": "DER-01",
                        "code": "C-DER-01",
                        "title": "Derived",
                        "statement": "Derived.",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_AND_RUST_VERIFIED",
                        "layer": "1_CORE",
                        "holds_on": ["T_HOST"],
                        "defines_terms": [],
                        "artifacts": {
                            "lean_file": "lean4/Core.lean",
                            "lean_module": "Core",
                            "receipt_json": "dag/derivations/lean_rec.json",
                            "lean_theorems": ["t1"],
                            "rust_checks": ["code/rust/src/checks/checks_g03/tests/test_ex.rs"],
                        },
                    },
                ],
                "edges": [
                    {"from": "OWE-01", "to": "DER-01", "kind": "supplies_terms", "note": "Supplies host."}
                ],
            }
            v1_path = root / "dag/derivation_dag.json"
            v1_path.write_text(json.dumps(v1), encoding="utf-8")
            out = root / "dag/v2"
            mig.migrate_v1_to_v2(v1_path=v1_path, taxonomy_dir=tax_dir, out_dir=out, repo_root=root)
            der_node = json.loads((out / mig.node_rel_path("DER-01")).read_text(encoding="utf-8"))
            self.assertEqual(der_node["gate_status"], "LEGACY_UNATTESTED")

    def test_der_52_preserves_registered_cargo_targets(self) -> None:
        root = TOOLS_DIR.parents[5]
        v1 = json.loads((root / "dag/derivation_dag.json").read_bytes())
        node = next(n for n in v1["nodes"] if n["id"] == "DER-52")
        shard = json.loads((root / "dag/v2" / mig.node_rel_path(node["id"])).read_bytes())
        manifest_cache: dict[str, mig.CargoTargets] = {}
        locators, _ = mig.build_artifact_locators(node, {}, root, {}, manifest_cache, {})
        checks = [loc for loc in locators if loc["kind"] == "rust_check"]
        self.assertEqual(len(checks), 4)
        self.assertEqual(checks, [loc for loc in shard["artifacts"] if loc["kind"] == "rust_check"])
        for loc in checks:
            self.assertEqual(loc["bound_sha256"], mig.sha256_bytes((root / loc["file"]).read_bytes()))
        module = "code/rust/math/information_theory/information/local_observation.rs"
        self.assertEqual(mig.resolve_rust_crate_target(module, manifest_cache, root), ("workspace", "file:local_observation"))

    def test_live_migrated_v2_store_integrity(self) -> None:
        repo_root = Path(__file__).resolve().parents[6]
        v2_root = repo_root / "dag/v2"
        manifest_path = v2_root / "manifest.json"
        if not manifest_path.is_file():
            self.skipTest("Live dag/v2/manifest.json not yet generated")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["schema_version"], "2.0.0")
        v1 = json.loads((repo_root / "dag/derivation_dag.json").read_bytes())
        counts = manifest["counts"]
        self.assertEqual(counts["nodes"], len(v1["nodes"]))
        self.assertEqual(counts["edges"], len(v1["edges"]))
        self.assertEqual(counts["lean_modules"], len(v1["lean_inventory"]))
        self.assertEqual(counts["lean_theorems"], sum(m["theorems_checked"] for m in v1["lean_inventory"]))

        node_files = list((v2_root / "nodes").rglob("*.json"))
        edge_files = list((v2_root / "edges").rglob("*.json"))
        self.assertEqual(len(node_files), counts["nodes"])
        self.assertEqual(len(edge_files), counts["edges"])

        # Verify doubly-linked invariant and no fabricated APPROVED edges
        outgoing_map: dict[str, set[str]] = {}
        incoming_map: dict[str, set[str]] = {}
        for nf in node_files:
            rel = nf.relative_to(repo_root).as_posix()
            self.assertLessEqual(len(rel), 101)
            self.assertNotIn(":", rel)
            nd = json.loads(nf.read_text(encoding="utf-8"))
            outgoing_map[nd["id"]] = set(nd["outgoing_edge_ids"])
            incoming_map[nd["id"]] = set(nd["incoming_edge_ids"])

        for ef in edge_files:
            rel = ef.relative_to(repo_root).as_posix()
            self.assertLessEqual(len(rel), 101)
            self.assertNotIn(":", rel)
            ed = json.loads(ef.read_text(encoding="utf-8"))
            self.assertEqual(ed["gate_status"], "LEGACY_UNATTESTED")
            self.assertEqual(ed["edge_terms_docs"], [])
            self.assertIn(ed["edge_id"], outgoing_map[ed["from_id"]])
            self.assertIn(ed["edge_id"], incoming_map[ed["to_id"]])


if __name__ == "__main__":
    unittest.main()

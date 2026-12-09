"""Tests for pluggable multi-domain taxonomy registries and DAG v2 taxonomy checks."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

try:
    from anomalon.omega_engine_operations.operations.dag.taxonomy import catalogue
except ImportError:
    import catalogue


class TestTaxonomyExtensions(unittest.TestCase):
    def test_subject_systems_and_extensions_load_cleanly(self) -> None:
        systems = catalogue.load_subject_systems()
        for req in ("MSC2020", "PhySH", "PhilPapers", "IEEE", "MeSH", "ATLA", "ACM_CCS"):
            self.assertIn(req, systems)

        base_vocab = catalogue.load_vocabulary(include_extensions=False)
        ext_vocab = catalogue.load_vocabulary(include_extensions=True)
        self.assertGreater(len(ext_vocab), len(base_vocab))
        for expected_key in (
            "control-systems-engineering",
            "clinical-epidemiology",
            "systematic-theology",
            "formal-verification-and-type-systems",
        ):
            self.assertIn(expected_key, ext_vocab)

    def test_validate_subject_refs_across_new_domains_and_custom_system(self) -> None:
        systems = catalogue.load_subject_systems()
        vocab = catalogue.load_vocabulary(include_extensions=True)

        valid_subjects = [
            {"system": "IEEE", "code": "Control_Systems", "key": "control-systems-engineering"},
            {"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"},
            {"system": "ATLA", "code": "ATLA:Systematic_Theology", "key": "systematic-theology"},
            {"system": "ACM_CCS", "code": "10003752", "key": "formal-verification-and-type-systems"},
        ]
        catalogue.validate_subject_refs(valid_subjects, systems, vocab)

        # Custom domain registration
        custom_systems = dict(systems)
        custom_systems["CUSTOM_BIO"] = {
            "system": "CUSTOM_BIO",
            "domain": "SyntheticBiology",
            "label": "Custom Bio Registry",
            "url": "https://example.org/bio",
            "code_pattern": r"^BIO-[0-9]{4}$",
            "cross_domain_default_edge": "motivates_bridge",
        }
        catalogue.validate_subject_refs(
            [{"system": "CUSTOM_BIO", "code": "BIO-0042"}], custom_systems, vocab
        )

        # Invalid code for MeSH fails closed
        with self.assertRaisesRegex(ValueError, "Invalid subject code"):
            catalogue.validate_subject_refs(
                [{"system": "MeSH", "code": "NOT_A_MESH_CODE"}], systems, vocab
            )

        # Unregistered system fails closed
        with self.assertRaisesRegex(ValueError, "Unregistered subject system"):
            catalogue.validate_subject_refs(
                [{"system": "UNKNOWN_SYS", "code": "123"}], systems, vocab
            )

    def test_generic_id_order_supports_domain_agnostic_prefixes(self) -> None:
        with self.assertRaisesRegex(ValueError, "Invalid canonical DAG ID"):
            catalogue.id_order("MED-001")
        ids = ["THEO-02", "ENG-10", "MED-001", "ENG-2"]
        ordered = sorted(ids, key=lambda x: catalogue.id_order(x, allow_generic=True))
        self.assertEqual(ordered, ["ENG-2", "ENG-10", "MED-001", "THEO-02"])

    def test_v2_taxonomy_invalidation_on_statement_change(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            v2_root = Path(tmp) / "v2"
            (v2_root / "nodes/ab").mkdir(parents=True)
            (v2_root / "edges").mkdir(parents=True)
            stmt = "Clinical trial bound."
            stmt_sha = hashlib.sha256(stmt.encode("utf-8")).hexdigest()
            (v2_root / "manifest.json").write_text(
                json.dumps({"schema_version": "2.0.0"}), encoding="utf-8"
            )
            node_path = v2_root / "nodes/ab/med-001.json"
            node_obj = {
                "schema_version": "2.0.0",
                "id": "MED-001",
                "statement": stmt,
                "statement_sha256": stmt_sha,
                "subjects": [{"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"}],
                "taxonomy_review": {"reviewed_statement_sha256": stmt_sha, "topic_review": "statement-reviewed"},
            }
            node_path.write_text(json.dumps(node_obj), encoding="utf-8")
            summary = catalogue.validate_v2_taxonomy(v2_root)
            self.assertEqual(summary["canonical_nodes"], 1)
            self.assertEqual(summary["systems_used"], {"MeSH": 1})

            # Mutate statement while keeping old reviewed_statement_sha256 -> must fail closed
            new_stmt = "Mutated clinical trial bound."
            node_obj["statement"] = new_stmt
            node_obj["statement_sha256"] = hashlib.sha256(new_stmt.encode("utf-8")).hexdigest()
            node_path.write_text(json.dumps(node_obj), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Reviewed claim changed"):
                catalogue.validate_v2_taxonomy(v2_root)

    def test_catalogue_cli_v2_root_resolves_external_repo_taxonomy(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ext_repo = Path(tmp)
            tax_dir = ext_repo / "dag/taxonomy"
            ext_dir = tax_dir / "vocabulary_extensions"
            v2_root = ext_repo / "dag/v2"
            (v2_root / "nodes/ab").mkdir(parents=True)
            (v2_root / "edges").mkdir(parents=True)
            ext_dir.mkdir(parents=True)

            (tax_dir / "subject_systems.json").write_text(
                json.dumps([
                    {
                        "system": "LEGAL",
                        "domain": "Law",
                        "label": "Legal Registry",
                        "url": "https://example.org/legal",
                        "code_pattern": r"^LEGAL-[0-9]{4}$",
                        "cross_domain_default_edge": "motivates_bridge",
                    }
                ]),
                encoding="utf-8",
            )
            (tax_dir / "vocabulary.json").write_text("[]", encoding="utf-8")
            (ext_dir / "legal.json").write_text(
                json.dumps([
                    {
                        "key": "contract-law",
                        "system": "LEGAL",
                        "code": "LEGAL-0101",
                        "label": "Contract Law",
                        "url": "https://example.org/legal/0101",
                        "title_pattern": "contract",
                    }
                ]),
                encoding="utf-8",
            )
            (v2_root / "manifest.json").write_text(
                json.dumps({
                    "schema_version": "2.0.0",
                    "subject_systems_ref": "dag/taxonomy/subject_systems.json",
                    "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
                }),
                encoding="utf-8",
            )
            stmt = "External contract rule."
            stmt_sha = hashlib.sha256(stmt.encode("utf-8")).hexdigest()
            node_path = v2_root / "nodes/ab/law-001.json"
            node_obj = {
                "schema_version": "2.0.0",
                "id": "LAW-001",
                "statement": stmt,
                "statement_sha256": stmt_sha,
                "subjects": [{"system": "LEGAL", "code": "LEGAL-0101", "key": "contract-law"}],
                "taxonomy_review": {"reviewed_statement_sha256": stmt_sha, "topic_review": "statement-reviewed"},
            }
            node_path.write_text(json.dumps(node_obj), encoding="utf-8")

            cat_script = Path(__file__).resolve().parent / "catalogue.py"
            ok = subprocess.run(
                [sys.executable, str(cat_script), "check", "--v2-root", str(v2_root)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(ok.returncode, 0, msg=ok.stderr)
            summary = json.loads(ok.stdout)
            self.assertEqual(summary["registered_subject_systems"], ["LEGAL"])
            self.assertEqual(summary["systems_used"], {"LEGAL": 1})

            # Bad code against custom LEGAL code_pattern must fail closed
            node_obj["subjects"][0] = {"system": "LEGAL", "code": "BAD_FORMAT_99"}
            node_path.write_text(json.dumps(node_obj), encoding="utf-8")
            bad = subprocess.run(
                [sys.executable, str(cat_script), "check", "--v2-root", str(v2_root), "--repo-root", str(ext_repo)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("Invalid subject code", bad.stderr)


if __name__ == "__main__":
    unittest.main()

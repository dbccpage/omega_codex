"""Integration controls for pinned sources, claim namespaces and the PostgreSQL handoff."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import yaml

from apps.codex_search.atlas.infrastructure.git_adapter import SubprocessGitRepository
from anomalon.omega_engine.operations.operations.dag.taxonomy.source_crosswalk import ATLAS, AtlasLinks, SourceTree, all_nodes, artifact_view, run
from anomalon.omega_engine.operations.operations.dag.taxonomy.contract_bindings import ContractBindings
from anomalon.omega_engine.operations.operations.dag.v2_tools.migrate_v1_to_v2 import node_rel_path


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def native(identifier, artifacts=()):
    statement = f"Recorded statement for {identifier}"
    pin = digest(statement.encode())
    return {"id": identifier, "statement": statement, "statement_sha256": pin, "bucket": "DERIVED",
            "subjects": [{"role": "primary", "statement_sha256": pin}],
            "holds_on": ["finite_carrier"], "taxonomy_review": {"slug": "reviewed-topic"},
            "artifacts": list(artifacts)}


def selection(**kwargs):
    return argparse.Namespace(**({"summary": False, "pair": None, "source": None,
                                 "atlas_claim": None, "tfqm_record": None, "dag_id": [], "postgres": False} | kwargs))


class CrosswalkTests(unittest.TestCase):
    def setUp(self):
        self.path = "fm/lean/Math/Example.lean"
        self.body = b"theorem example_value : True := by trivial\n"
        self.proof = {"kind": "lean_decl", "role": "primary_lean_proof", "file": self.path,
                      "source_sha256": digest(self.body)}
        self.first, self.second = native("DER-12", [self.proof]), native("DER-13", [self.proof])
        self.map = {
            "revision": "9" * 40, "sources": {"ledger": "atlas/atlas_claim_ledger.md"},
            "claims": [
                {"claim_id": "P-1", "dag": [{"dag_id": "DER-12", "relation": "registered_claim"},
                                            {"dag_id": "DER-13", "relation": "package_context"}]},
                {"claim_id": "P-2", "dag": [{"dag_id": "DER-12", "relation": "scoped_recovery"}]},
            ],
            "dag_to_ledger": {"DER-12": {"primary": ["P-1"], "claim_specific": ["P-2"]},
                              "DER-13": {"context": ["P-1"]}},
            "tfqm_source_claims": [{"claim_id": "P-1", "dag_id": "DER-404"}],
        }

    def tree(self):
        entries = {ATLAS: yaml.safe_dump(self.map).encode(), self.path: self.body,
                   "dag/v2/manifest.json": b'{"counts":{"nodes":2}}'}
        for node in (self.first, self.second):
            entries["dag/v2/" + node_rel_path(node["id"])] = json.dumps(node).encode()
        return SourceTree("1" * 40, {p: digest(raw).encode() for p, raw in entries.items()}, entries.__getitem__)

    def test_source_reports_shared_native_nodes_and_ledger_scopes(self):
        result, ok = run(self.tree(), selection(source=self.path))
        self.assertTrue(ok)
        self.assertEqual(result["source"]["sha256"], digest(self.body))
        self.assertEqual(result["source"]["governance"]["status"], "missing")
        self.assertEqual({n["dag_id"] for n in result["nodes"]}, {"DER-12", "DER-13"})
        links = {n["dag_id"]: [(link["claim_id"], link["scope"]) for link in n["atlas_links"]]
                 for n in result["nodes"]}
        self.assertCountEqual(links["DER-12"], [("P-1", "primary"), ("P-2", "claim_specific")])
        self.assertEqual(links["DER-13"], [("P-1", "context")])
        self.assertEqual(result["source"]["reviewed_pairs"], [])

    def test_claim_stays_in_its_ledger_namespace_and_duplicates_fail(self):
        result, _ = run(self.tree(), selection(atlas_claim="P-1"))
        self.assertEqual([n["dag_id"] for n in result["nodes"]], ["DER-12", "DER-13"])
        with self.assertRaisesRegex(ValueError, "Unknown claim"):
            run(self.tree(), selection(atlas_claim="DER-12"))
        self.map["claims"].append(self.map["claims"][0])
        with self.assertRaisesRegex(ValueError, "Duplicate Atlas"):
            AtlasLinks(self.tree())

    def test_summary_and_target_reject_stale_statement_or_subject(self):
        for field in ("statement", "subjects"):
            with self.subTest(field=field):
                self.first = native("DER-12")
                if field == "statement":
                    self.first[field] += " changed"
                else:
                    self.first[field][0]["statement_sha256"] = "0" * 64
                with self.assertRaisesRegex(ValueError, "Stale statement or subject"):
                    list(all_nodes(self.tree()))
                with self.assertRaisesRegex(ValueError, "Stale statement or subject"):
                    run(self.tree(), selection(dag_id=["DER-12"]))

    def test_source_rejects_wrong_kind_and_receipt_target_is_labeled(self):
        self.second["artifacts"] = [dict(self.proof, kind="external_uri")]
        result, _ = run(self.tree(), selection(source=self.path))
        self.assertEqual([n["dag_id"] for n in result["nodes"]], ["DER-12"])
        tree = self.tree()
        bindings = ContractBindings(tree)
        view = artifact_view(tree, bindings, self.second["artifacts"][0])
        self.assertEqual(view["source_status"], "invalid_source_locator")
        check = {"kind": "rust_check", "role": "rust_check", "file": "code/rust/t.rs",
                 "bound_sha256": "2" * 64, "receipt_path": "r.json"}
        tree.paths[check["file"]] = "3" * 40
        view = artifact_view(tree, bindings, check)
        self.assertEqual(view["source_status"], "receipt_pin")
        self.assertNotIn("recorded_sha256", view)

    def test_database_sees_raw_native_review_for_summary_and_target(self):
        def compare(revision, expected, *, repo_root, tree):
            self.assertEqual(tree.revision, revision)
            self.assertEqual(revision, "1" * 40)
            self.assertEqual(expected[0]["taxonomy_review"], self.first["taxonomy_review"])
            self.assertEqual(expected[0]["artifacts"], [self.proof])
            return {"status": "mismatch", "differences": [{"field": "taxonomy_review.slug"}]}
        with patch("anomalon.omega_engine.operations.operations.dag.taxonomy.check_source_database.check_database", side_effect=compare):
            for options in (selection(dag_id=["DER-12"], postgres=True), selection(summary=True, postgres=True)):
                result, ok = run(self.tree(), options)
                self.assertFalse(ok)
                self.assertEqual(result["database"]["differences"], [{"field": "taxonomy_review.slug"}])

    def test_snapshot_reads_committed_regular_modes_and_preserves_adapter_default(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "Example.lean"
            path.write_bytes(self.body)
            (root / "Alias.lean").symlink_to(path.name)
            (root / "executable.rs").write_bytes(b"fn main() {}")
            (root / "executable.rs").chmod(0o755)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                            "commit", "-qm", "fixture"], cwd=root, check=True)
            path.write_bytes(b"dirty")
            repo = SubprocessGitRepository(root)
            sha = repo.resolve_commit("HEAD").unwrap()
            with repo.open_snapshot_blobs(sha) as opened:
                paths, read = opened.unwrap()
                self.assertIn("Alias.lean", paths)
                self.assertEqual(read("Alias.lean"), b"Example.lean")
            with repo.open_snapshot_blobs(sha, regular_only=True) as opened:
                tree = SourceTree(sha, *opened.unwrap())
                self.assertEqual(set(tree.paths), {"Example.lean", "executable.rs"})
                self.assertEqual(tree.sha256("Example.lean"), digest(self.body))


if __name__ == "__main__":
    unittest.main()

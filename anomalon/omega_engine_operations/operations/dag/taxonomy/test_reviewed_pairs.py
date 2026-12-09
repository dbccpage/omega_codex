import hashlib
import json
import unittest
from copy import deepcopy
from types import SimpleNamespace

from anomalon.omega_engine_operations.operations.dag.taxonomy.reviewed_pairs import PAIRS, reviewed_pair, source_pairs


class Tree(dict):
    @property
    def paths(self):
        return self

    def read(self, path):
        return self[path].encode()

    def sha256(self, path):
        return hashlib.sha256(self.read(path)).hexdigest()


class PairTest(unittest.TestCase):
    def setUp(self):
        self.lean = "fm/lean/Test/Proof.lean"
        self.rust = "code/rust/test/src/check.rs"
        self.manifest = "code/rust/test/Cargo.toml"
        self.root = "code/rust/test/src/lib.rs"
        self.paper = "experiments/test/paper_claim_ledger.md"
        self.master = "atlas/atlas_claim_ledger.md"
        self.tree = Tree({
            self.lean: "namespace Test\n/-\ntheorem claimed := by trivial\n-/\n"
                       "section\nlemma claimed : True := by trivial\nend\nend Test\n",
            self.rust: 'const TEXT: &str = r#"\npub fn check() {}\n"#;\n'
                       '/*\npub fn check() {}\n*/\npub fn check() {}\n',
            self.manifest: '[package]\nname = "test-crate"\n',
            self.root: "pub mod check;\n",
            self.paper: "# Ledger\n## EXP-1 · First\nNative reference DER-1.\n## EXP-2 · Second\nDER-2.\n",
            self.master: "# Master\n## EXP-1 · Registered\nProof.\n## Appendix\n### EXP-1 · Source record\n",
        })
        self.row = {
            "pair_id": "tested-pair", "claim_id": "EXP-1", "paper": self.paper, "dag_ids": ["DER-1"],
            "lean": {"path": self.lean, "symbols": [{"name": "Test.claimed", "line": 6}],
                     "sha256": self.tree.sha256(self.lean)},
            "rust": {"path": self.rust, "symbols": [{"name": "test_crate::check::check", "line": 7}],
                     "sha256": self.tree.sha256(self.rust)},
            "terms": "Finite input.", "control": "A constant output is insufficient.", "evidence": [self.manifest],
        }
        self.node = {"id": "DER-1", "artifacts": [
            {"kind": "lean_decl", "role": "primary_lean_proof", "file": self.lean,
             "theorems": ["claimed"], "source_sha256": self.tree.sha256(self.lean)},
            {"kind": "local_disk", "role": "rust_implementation", "path": self.rust,
             "content_sha256": self.tree.sha256(self.rust)},
        ]}
        self.atlas = SimpleNamespace(edition={"ledger": self.master}, claims={"EXP-1": {"ledger_lines": "2-3"}},
                                     by_node={"DER-1": [{"claim_id": "EXP-1", "scope": "primary",
                                                         "relations": [{"dag_id": "DER-1", "relation": "registered_claim"}]}]})
        self.bindings = SimpleNamespace(current_path=lambda p: p, matches_edition=lambda old, new: old == new,
                                        lookup=lambda p: {"path": p})

    def run_pair(self, selector="EXP-1"):
        self.tree[PAIRS] = json.dumps([self.row])
        return reviewed_pair(self.tree, self.atlas, self.bindings, selector, lambda t, i: self.node)

    def test_reviewed_pair_by_id_and_claim_and_ledger_only(self):
        row, nodes = self.run_pair("tested-pair")
        self.assertEqual(nodes, [self.node])
        self.assertEqual(row["lean"]["governance"], {"path": self.lean})
        self.row["dag_ids"] = []
        self.assertEqual(self.run_pair()[1], [])
        self.assertEqual(source_pairs(self.tree, "other.rs"), [])
        self.assertEqual(source_pairs(self.tree, self.rust)[0]["source_status"], "matches")

    def test_reverse_source_reports_stale_and_missing_pin(self):
        self.run_pair()
        self.tree[self.rust] += "// Changed bytes.\n"
        ref, = source_pairs(self.tree, self.rust)
        self.assertEqual((ref["pair_id"], ref["language"], ref["source_status"]), ("tested-pair", "rust", "digest_mismatch"))
        self.assertNotEqual(ref["recorded_sha256"], ref["observed_sha256"])
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            self.run_pair()
        del self.tree[self.rust]
        ref, = source_pairs(self.tree, self.rust)
        self.assertEqual((ref["source_status"], ref["observed_sha256"]), ("missing", None))

    def test_text_mentions_wrong_qualifier_wrong_declaration_and_invalid_lines(self):
        for language, name, line in [
            ("lean", "Test.claimed", 3), ("lean", "Other.claimed", 6), ("lean", "Test.claimed", True),
            ("rust", "test_crate::check::check", 2), ("rust", "test_crate::check::check", 5),
            ("rust", "other::check::check", 7), ("rust", "test_crate::unrelated::check", 7),
            ("rust", "test_crate::check::other", 7),
        ]:
            with self.subTest(name=name, line=line):
                saved = self.row[language]["symbols"]
                self.row[language]["symbols"] = [{"name": name, "line": line}]
                with self.assertRaises(ValueError):
                    self.run_pair()
                self.row[language]["symbols"] = saved

    def test_rust_requires_the_unconditional_module_at_its_actual_source(self):
        for root in ('#[path = "different.rs"]\npub mod check;\n',
                     '#[cfg(feature = "optional")]\npub mod check;\n',
                     'mod nested {\npub mod check;\n}\n', '// pub mod check;\n'):
            with self.subTest(root=root):
                self.tree[self.root] = root
                with self.assertRaisesRegex(ValueError, "public Rust module"):
                    self.run_pair()
        self.tree[self.root] = '#![cfg(feature = "optional")]\npub mod check;\n'
        with self.assertRaisesRegex(ValueError, "Conditional Rust"):
            self.run_pair()
        self.tree[self.root] = "pub mod check;\n"
        self.tree[self.rust.replace("check.rs", "check/mod.rs")] = "pub fn check() {}\n"
        with self.assertRaisesRegex(ValueError, "public Rust module"):
            self.run_pair()

    def test_nonmaster_reference_must_be_in_unique_claim_section(self):
        for content in (
            "## EXP-1\nSee only DER-10.\n## EXP-2\nDER-1\n",
            "## EXP-1\n<!-- DER-1 -->\n",
            "## EXP-1\n~~~\nDER-1\n~~~\n",
            "## EXP-1\nNo node.\n## EXP-1\nDER-1\n",
            "~~~\n## EXP-1\nDER-1\n~~~\n",
        ):
            with self.subTest(content=content):
                self.tree[self.paper] = content
                with self.assertRaises(ValueError):
                    self.run_pair()
        self.tree[self.paper] = "## EXP-1\n### Native links\n[DER-1](node.md)\n"
        self.assertEqual(self.run_pair()[1], [self.node])

    def test_master_ledger_span_disambiguates_import_and_requires_explicit_link(self):
        self.row["paper"] = self.master
        self.assertEqual(self.run_pair()[1], [self.node])
        self.row["dag_ids"] = []
        with self.assertRaisesRegex(ValueError, "relation"):
            self.run_pair()
        self.row["dag_ids"] = ["DER-1"]
        link = self.atlas.by_node["DER-1"][0]
        for key, value in (("scope", "context"), ("relations", []),
                           ("relations", [{"dag_id": "DER-1", "relation": "graph_context"}]),
                           ("relations", [{"dag_id": "DER-1", "relation": "same_id"}]),
                           ("relations", [{"dag_id": "DER-2", "relation": "registered_claim"}])):
            with self.subTest(key=key, value=value):
                saved = link[key]
                link[key] = value
                with self.assertRaisesRegex(ValueError, "relation"):
                    self.run_pair()
                link[key] = saved
        self.tree[self.master] += "\n## EXP-1 · Competing primary heading\n"
        with self.assertRaisesRegex(ValueError, "one ledger section"):
            self.run_pair()

    def test_nested_forward_claim_specific_relations_and_missing_inverse(self):
        self.row["paper"] = self.master
        forward = [{"dag_id": "DER-1", "relations": [{"relation": "ledger_comparison"}, {"relation": "scoped_recovery"}]}]
        self.atlas.claims["EXP-1"]["dag"] = forward
        self.atlas.by_node["DER-1"][0].update(scope="claim_specific", relations=forward)
        self.assertEqual(self.run_pair()[1], [self.node])
        self.atlas.by_node.clear()
        for selection in (["DER-1"], []):
            self.row["dag_ids"] = selection
            with self.assertRaisesRegex(ValueError, "relation"):
                self.run_pair()

    def test_native_evidence_requires_the_role_kind_field_hash_and_registered_theorem(self):
        original = self.node["artifacts"]
        for index, replacement in (
            (0, {"role": "secondary_lean_source"}), (0, {"file": "old/unrelated.lean", "path": self.lean}),
            (0, {"theorems": ["other"]}), (0, {"theorems": "unclaimed"}),
            (0, {"source_sha256": "", "content_sha256": self.tree.sha256(self.lean)}),
            (1, {"kind": "rust_check"}), (1, {"role": "tfq_primary_rust_module"}),
            (1, {"path": "wrong.rs", "file": self.rust}), (1, {"content_sha256": "0" * 64}),
        ):
            with self.subTest(index=index, replacement=replacement):
                self.node["artifacts"] = deepcopy(original)
                self.node["artifacts"][index].update(replacement)
                with self.assertRaisesRegex(ValueError, "pinned"):
                    self.run_pair()

    def test_historical_locator_requires_same_edition(self):
        self.node["artifacts"][0]["file"] = "lean4/Proof.lean"
        self.bindings.current_path = lambda p: self.lean if p == "lean4/Proof.lean" else p
        with self.assertRaisesRegex(ValueError, "pinned"):
            self.run_pair()
        self.bindings.matches_edition = lambda old, new: (old, new) == ("lean4/Proof.lean", self.lean)
        self.assertEqual(self.run_pair()[1], [self.node])

    def test_rejects_missing_evidence_and_ambiguous_selector(self):
        self.row["evidence"].append("missing.tsv")
        with self.assertRaisesRegex(ValueError, "Missing reviewed evidence"):
            self.run_pair()
        self.tree[PAIRS] = json.dumps([self.row, self.row])
        with self.assertRaisesRegex(ValueError, "one reviewed pair"):
            reviewed_pair(self.tree, self.atlas, self.bindings, "EXP-1", None)


if __name__ == "__main__":
    unittest.main()

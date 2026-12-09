"""Tests for exact comparison of a supplied directory inventory with Git paths."""

import unittest

try:
    from anomalon.omega_engine_operations.operations.dag.taxonomy import compare_inventory
except ImportError:
    import compare_inventory


class TestInventoryComparison(unittest.TestCase):
    def test_case_only_candidates_do_not_count_as_exact_matches(self):
        supplied = {"lean4": {"_files": ["Same.lean", "AutoP.lean", "Missing.lean"]}}
        tracked = {"lean4/Same.lean", "lean4/Autop.lean", "lean4/Extra.lean", "experiments/Other.md"}
        summary, table = compare_inventory.compare(supplied, dict.fromkeys(tracked, "blob"))
        self.assertEqual(summary["lean4"], {
            "supplied": 3,
            "tracked": 3,
            "exact_path_match": 1,
            "case_only_candidates": 1,
            "supplied_only_unpaired": 1,
            "git_only_unpaired": 1,
        })
        self.assertIn("case-only-candidate\tlean4/AutoP.lean\tlean4/Autop.lean", table)

    def test_ambiguous_case_collision_gets_no_pair(self):
        supplied = {"lean4": {"_files": ["Cfg.lean"]}}
        tracked = {"lean4/CFG.lean", "lean4/cfg.lean"}
        summary, _ = compare_inventory.compare(supplied, dict.fromkeys(tracked, "blob"))
        self.assertEqual(summary["lean4"]["case_only_candidates"], 0)

    def test_distinguishes_historical_blob_evidence_from_attachment_names(self):
        supplied = {"lean4": {"_files": ["Ab.lean", "Cd.lean", "Ef.lean"]}}
        tracked = {"lean4/AB.lean": "same", "lean4/CD.lean": "new", "lean4/EF.lean": "c"}
        prior = {"lean4/Ab.lean": "same", "lean4/Cd.lean": "old"}
        summary, table = compare_inventory.compare(supplied, tracked, prior)
        self.assertEqual(summary["lean4"]["case_only_git_history"],
                         {"same-git-blob": 1, "different-git-blob": 1, "old-spelling-absent": 1})
        self.assertIn("lean4/Cd.lean\tlean4/CD.lean\tdifferent-git-blob", table)

    def test_pairs_unique_blobs_at_a_new_spelling(self):
        supplied = {"lean4": {"old_folder": {"_files": ["proof_v1.lean"]}}}
        left = "lean4/old_folder/proof_v1.lean"
        right = "lean4/OldFolder/ProofV1.lean"
        summary, table = compare_inventory.compare(supplied, {right: "proof"}, {left: "proof"})
        self.assertEqual(summary["lean4"]["unique_blob_path_candidates"], 1)
        self.assertEqual(summary["lean4"]["supplied_only_unpaired"], 0)
        self.assertEqual(summary["lean4"]["git_only_unpaired"], 0)
        self.assertIn(f"unique-blob-path-candidate\t{left}\t{right}\tsame-git-blob", table)

    def test_blob_pair_requires_unique_old_and_new_blobs_and_a_new_destination(self):
        supplied = {"lean4": {"_files": ["Old.lean"]}}
        left = "lean4/Old.lean"
        right = "lean4/New.lean"
        fixtures = [
            ({left: "proof", "archive/Copy.lean": "proof"}, {right: "proof"}),
            ({left: "proof"}, {right: "proof", "archive/Copy.lean": "proof"}),
            ({left: "proof", right: "earlier"}, {right: "proof"}),
            ({left: "proof"}, {"archive/New.lean": "proof"}),
        ]
        for prior, tracked in fixtures:
            with self.subTest(prior=prior, tracked=tracked):
                summary, _ = compare_inventory.compare(supplied, tracked, prior)
                self.assertEqual(summary["lean4"]["unique_blob_path_candidates"], 0)
                self.assertEqual(summary["lean4"]["supplied_only_unpaired"], 1)

    def test_rejects_invalid_duplicate_and_overlapping_names(self):
        fixtures = [
            {"lean4": {"_files": ["../outside.lean"]}},
            {"lean4": {"_files": ["A.lean", "A.lean"]}},
            {"lean4": {"x": {"_files": ["a"]}, "_files": ["x"]}},
            {"lean4": {"_files": "string"}},
        ]
        for tree in fixtures:
            with self.subTest(tree=tree), self.assertRaises(ValueError):
                compare_inventory.compare(tree, {})

    def test_duplicate_json_keys_fail_explicitly(self):
        with self.assertRaisesRegex(ValueError, "Duplicate inventory key"):
            compare_inventory.unique_keys([("lean4", {}), ("lean4", {})])


if __name__ == "__main__":
    unittest.main()

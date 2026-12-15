"""Failure tests for the P2-E00 checker. A mismatch must fail the assertion."""

from __future__ import annotations

import ast
import hashlib
import inspect
import json
import unittest

import p2_e00_check as checker


class CensusChecks(unittest.TestCase):
    def test_segment_coverage_rejects_gap_and_overlap(self) -> None:
        self.assertEqual(checker.segment_coverage(5, [(0, 5)]), "covered")
        self.assertEqual(checker.segment_coverage(0, []), "empty")
        self.assertNotEqual(checker.segment_coverage(5, [(0, 4)]), "covered")
        self.assertEqual(checker.segment_coverage(5, [(0, 4)]), "gap")
        self.assertEqual(checker.segment_coverage(5, [(0, 3), (2, 5)]), "overlap")
        self.assertNotEqual(checker.segment_coverage(0, [(0, 0)]), "empty")

    def test_coverage_equation_requires_the_empty_file(self) -> None:
        admitted = ["a.py", "empty.py"]
        batched = ["a.py", "a.py"]
        self.assertEqual(checker.coverage_equation(admitted, batched, ["empty.py"]), [])
        missing = checker.coverage_equation(admitted, batched, [])
        self.assertTrue(any(item.startswith("admitted_without_coverage") for item in missing))
        outside = checker.coverage_equation(["a.py"], ["a.py", "other.py"], [])
        self.assertTrue(any(item.startswith("batch_outside_manifest") for item in outside))

    def test_empty_receipt_rejects_a_semantic_sentence(self) -> None:
        digest = hashlib.sha256(b"").hexdigest()
        self.assertEqual(checker.empty_file_defects(0, digest, [], None), [])
        self.assertIn(
            "semantic_invented",
            checker.empty_file_defects(0, digest, [], "this file initializes the package"),
        )

    def test_batch_hash_uses_the_manifest_bytes(self) -> None:
        files = [{"path": "a.py", "seg_index": 1, "sha256": "abc"}]
        digest = checker.batch_input_sha256(files)
        self.assertEqual(digest, hashlib.sha256(b"a.py#1:abc\n").hexdigest())
        self.assertNotEqual(digest, hashlib.sha256(b"a.py#1:abd\n").hexdigest())

    def test_fold_patch_keeps_records(self) -> None:
        original = b'{"structure":"eis","records":[{"id":"a"}],"slop_exclusions":[]}'
        patched = checker.patch_fold_bytes(original)
        parsed = json.loads(patched.decode("utf-8"))
        self.assertEqual(parsed["coverage_index"], "coverage_index.json")
        parsed.pop("coverage_index")
        self.assertEqual(parsed, json.loads(original.decode("utf-8")))

    def test_layer_counts_stay_distinct(self) -> None:
        counts = checker.layer_counts(2, 2)
        self.assertEqual(counts["structure_fold_records"], 2)
        self.assertEqual(counts["subfold_records"], 2)
        self.assertNotIn("records", counts)

    def test_assignment_fails_when_a_path_is_repeated_or_missing(self) -> None:
        self.assertEqual(checker.assignment_defects([("a", "g"), ("b", "h")], {"a", "b"}), [])
        repeated = checker.assignment_defects([("a", "g"), ("a", "h")], {"a"})
        self.assertTrue(any(item.startswith("repeated_membership") for item in repeated))
        missing = checker.assignment_defects([("a", "g")], {"a", "b"})
        self.assertTrue(any(item.startswith("union_mismatch") for item in missing))

    def test_exclusion_index_fails_when_a_child_row_is_absent(self) -> None:
        arrays = {("child.json", "slop_exclusions"): [{"path": "a", "note": "kept"}]}
        refs = [
            {
                "field": "slop_exclusions",
                "index": 0,
                "path": "child.json",
                "sha256": checker.canonical_hash(arrays[("child.json", "slop_exclusions")][0]),
            }
        ]
        self.assertEqual(checker.exclusion_index_defects(refs, arrays), [])
        self.assertTrue(checker.exclusion_index_defects([], arrays))

    def test_preservation_detects_a_dropped_source(self) -> None:
        parent = {
            "modality": "implementation",
            "sources": [{"path": "a.py", "sha256": "aa", "lines": [1, 2]}],
            "assumptions": ["keep"],
            "counterexamples": [],
            "residual": [],
        }
        child = {
            "modality": "implementation",
            "sources": [],
            "assumptions": ["keep"],
            "counterexamples": [],
            "residual": [],
        }
        self.assertIn("source", checker.preservation_losses(parent, child))
        self.assertEqual(checker.preservation_losses(parent, dict(parent)), [])

    def test_batch_ranges_do_not_invent_missing_batch_files(self) -> None:
        self.assertEqual(checker.range_cover_defects([(1, 3), (4, 5)], [1, 2, 3, 4, 5]), [])
        self.assertTrue(checker.range_cover_defects([(1, 2)], [1, 2, 3]))
        self.assertEqual(checker.range_cover_defects([(8, 10)], [8, 10]), [])

    def test_epic_assignment_matches_directory_boundaries(self) -> None:
        moscow = "experiments/anomalon/omega_engine_moscow/"
        self.assertEqual(checker.epic_for_path(moscow + "govt/a.py"), "P2-E10")
        self.assertEqual(checker.epic_for_path(moscow + "README.md"), "P2-E01")
        self.assertEqual(checker.epic_for_path(moscow + "woland_v0001/contracts.py"), "P2-E02")
        self.assertEqual(checker.epic_for_path(moscow + "pfp/x.py"), "P2-E14")
        self.assertEqual(checker.epic_for_path(moscow + "symbol_game/x.py"), "P2-E15")
        self.assertEqual(checker.epic_for_path(moscow + "operads/x.py"), "P2-E09")
        self.assertEqual(checker.epic_for_path("code/rust/math/a.rs"), "P2-E22")
        self.assertEqual(checker.epic_for_path("code/rust/core/a.rs"), "P2-E21")
        self.assertEqual(checker.epic_for_path("code/rust/lib.rs"), "P2-E22")
        self.assertEqual(checker.epic_for_path("other/a.rs"), "UNASSIGNED")

    def test_partition_is_disjoint_and_bounded(self) -> None:
        epic = "P2-E10"
        root = "experiments/anomalon/omega_engine_moscow/govt/"
        paths = [root + "a.py", root + "b/c.py", root + "b/d.py"]
        groups = checker.partition_epic(epic, paths)
        seen: list[str] = []
        for group in groups:
            self.assertLessEqual(len(group["paths"]), checker.MAX_LEAF)
            seen.extend(group["paths"])
        self.assertEqual(checker.assignment_defects([(path, "g") for path in seen], set(paths)), [])
        wide = [root + f"n/{index}.py" for index in range(checker.MAX_LEAF + 1)]
        wide_groups = checker.partition_epic(epic, wide)
        self.assertGreater(len(wide_groups), 1)
        self.assertTrue(all(len(group["paths"]) <= checker.MAX_LEAF for group in wide_groups))

    def test_integrity_exit_is_computed_from_defects(self) -> None:
        self.assertEqual(checker.integrity_exit([]), 0)
        self.assertEqual(checker.integrity_exit(["segment_coverage:gap:a.py"]), 1)
        self.assertNotIn("verdict", inspect.signature(checker.integrity_exit).parameters)

    def test_python_import_does_not_invent_an_ambiguous_target(self) -> None:
        index = {"pkg.mod": ["experiments/one/pkg/mod.py", "experiments/two/pkg/mod.py"]}
        node = ast.parse("import pkg.mod").body[0]
        edges = checker.resolve_python("experiments/one/app.py", node, index, set(index["pkg.mod"]))
        self.assertEqual(edges[0]["evidence"], "ambiguous")
        self.assertIsNone(edges[0]["target"])

    def test_git_path_unquotes_octal_utf8(self) -> None:
        raw = b'"code/rust/math/algebrica/trigonometry/svg/right-triangle-trigonometry\\342\\200\\2233.svg"'
        path = checker.git_path(raw)
        self.assertTrue(path.startswith("code/rust/"))
        self.assertIn("\u2013", path)
        self.assertEqual(path[-5:], "3.svg")
        self.assertEqual(checker.git_path(b"code/rust/lib.rs"), "code/rust/lib.rs")
        self.assertNotEqual(path, raw.decode("ascii"))

    def test_admitted_bytes_are_the_git_blob_or_its_crlf_expansion(self) -> None:
        blob = b"a\nb\n"
        expanded = blob.replace(b"\n", b"\r\n")
        identity = checker.admitted_byte_string(blob, hashlib.sha256(blob).hexdigest(), len(blob))
        self.assertEqual(identity["relation"], "git_blob")
        self.assertEqual(identity["admitted"], blob)
        crlf = checker.admitted_byte_string(blob, hashlib.sha256(expanded).hexdigest(), len(expanded))
        self.assertEqual(crlf["relation"], "lf_to_crlf")
        self.assertEqual(crlf["admitted"], expanded)
        self.assertNotEqual(crlf["git_blob_sha256"], hashlib.sha256(expanded).hexdigest())
        mismatch = checker.admitted_byte_string(blob, "0" * 64, len(blob))
        self.assertEqual(mismatch["relation"], "mismatch")
        self.assertIsNone(mismatch["admitted"])
        mixed = b"a\r\nb\n"
        mixed_expanded = mixed.replace(b"\n", b"\r\n")
        refused = checker.admitted_byte_string(
            mixed, hashlib.sha256(mixed_expanded).hexdigest(), len(mixed_expanded)
        )
        self.assertEqual(refused["relation"], "mismatch")
        self.assertIsNone(refused["admitted"])
        empty = checker.admitted_byte_string(b"", hashlib.sha256(b"").hexdigest(), 0)
        self.assertEqual(empty["relation"], "git_blob")
        self.assertEqual(empty["admitted"], b"")
        typed = checker.admitted_byte_string(b"a", None, True)
        self.assertEqual(typed["relation"], "manifest_type")
        self.assertIsNone(typed["admitted"])

    def test_rust_mod_resolves_under_the_file_stem(self) -> None:
        path = "src/rust/omega_engine/woland_v013/src/lean.rs"
        target = "src/rust/omega_engine/woland_v013/src/lean/compiler.rs"
        edges = checker.rust_edges(path, "mod compiler;\n", {target}, {})
        mod_edges = [edge for edge in edges if edge["kind"] == "rust_mod"]
        self.assertEqual(mod_edges[0]["target"], target)
        self.assertEqual(mod_edges[0]["evidence"], "static")
        sibling = checker.rust_edges(path, "mod compiler;\n", {"src/rust/omega_engine/woland_v013/src/compiler.rs"}, {})
        self.assertIsNone(sibling[0]["target"])

    def test_local_crate_use_is_not_external(self) -> None:
        lib = "src/rust/omega_engine/woland_v013/src/lib.rs"
        edges = checker.rust_edges(
            "src/rust/omega_engine/woland_v013/src/main.rs",
            "use woland_v013::Profile;\n",
            {lib},
            {"woland_v013": lib},
        )
        use_edges = [edge for edge in edges if edge["kind"] == "rust_use"]
        self.assertEqual(use_edges[0]["target"], lib)
        self.assertEqual(use_edges[0]["evidence"], "static")
        external = checker.rust_edges("src/lib.rs", "use serde_json::json;\n", set(), {})
        self.assertEqual(external[0]["evidence"], "external")
        self.assertIsNone(external[0]["target"])

    def test_mechanism_tests_follow_named_paths(self) -> None:
        canon = "experiments/anomalon/omega_engine_moscow/woland_v0001/contracts.py"
        obligations = [
            {"id": "T-W-020-001", "file": "experiments/anomalon/omega_engine_moscow/tests/test_woland_pciv_cogops_domain.py", "source_paths": [], "title": "pciv commit-reveal rejects a tampered digest."},
            {"id": "T-CANON", "file": canon, "source_paths": []},
        ]
        self.assertEqual(checker.tests_for_paths(obligations, {canon}), ["T-CANON"])

    def test_batch_segment_hash_uses_admitted_bytes(self) -> None:
        content = b"abc\n"
        digest = hashlib.sha256(content).hexdigest()
        item = {"path": "a.py", "seg_index": 1, "sha256": digest, "byte_range": [0, len(content)]}
        batches = [
            {
                "batch_id": "B0001",
                "input_sha256": checker.batch_input_sha256([item]),
                "files": [item],
            }
        ]
        self.assertEqual(checker.batch_segment_defects(batches, {"a.py": content}), [])
        wrong = dict(item)
        wrong["sha256"] = "f" * 64
        defects = checker.batch_segment_defects(
            [{"batch_id": "B0001", "input_sha256": "0" * 64, "files": [wrong]}],
            {"a.py": content},
        )
        self.assertTrue(any(entry.startswith("batch_file_sha256:") for entry in defects))
        whole = b"abcd"
        file_sha = hashlib.sha256(whole).hexdigest()
        left = {"path": "b.py", "seg_index": 1, "sha256": file_sha, "byte_range": [0, 2]}
        right = {"path": "b.py", "seg_index": 2, "sha256": file_sha, "byte_range": [3, 4]}
        split = checker.batch_segment_defects(
            [
                {"batch_id": "B0002", "input_sha256": checker.batch_input_sha256([left]), "files": [left]},
                {"batch_id": "B0003", "input_sha256": checker.batch_input_sha256([right]), "files": [right]},
            ],
            {"b.py": whole},
        )
        self.assertTrue(any(entry.startswith("batch_segment_rejoin:") for entry in split))

    def test_relative_import_resolves_one_file(self) -> None:
        known = {"experiments/one/pkg/mod.py"}
        node = ast.parse("from . import mod").body[0]
        edges = checker.resolve_python("experiments/one/pkg/app.py", node, {}, known)
        self.assertEqual(edges[0]["target"], "experiments/one/pkg/mod.py")
        self.assertEqual(edges[0]["evidence"], "static")


if __name__ == "__main__":
    unittest.main()

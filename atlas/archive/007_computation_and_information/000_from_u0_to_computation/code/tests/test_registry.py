"""Regression controls for historical evidence and checkout-independent source identity."""
import json
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from checkout_sources import check_source_bytes, check_visible_capture
from custody import ROOT, relative, revision_bytes
from graph_checks import check_requested_readings
from registry import first_difference, published_record


class ReceiptValidation(unittest.TestCase):
    def test_logical_and_physical_dag_paths_agree(self):
        for name in ("computation_dag.json", "derivations/boundary_counts.json"):
            physical = Path(ROOT, "dag", name)
            self.assertTrue(physical.is_file())
            self.assertEqual(ROOT / name, physical)
            self.assertEqual(ROOT.joinpath(*name.split("/")), physical)
            self.assertEqual(ROOT / "dag" / name, physical)
        self.assertEqual(ROOT / "sources" / "derivations", Path(ROOT, "sources", "derivations"))

    def test_changed_allowed_axiom_fails(self):
        path = "derivations/boundary_counts.json"
        registry = json.loads((ROOT / "code/claims.json").read_bytes())
        expected = published_record(registry[path])
        changed = json.loads(json.dumps(expected))
        decl = "ComputationReview.BoundaryCounts.pin_reads_entry"
        changed["native"]["lean_axioms"][decl] = []
        self.assertIn(decl, first_difference(expected, changed))
        with tempfile.TemporaryDirectory() as tmp:
            experiment = Path(tmp) / "atlas/archive/007_computation_and_information/000_from_u0_to_computation"
            copy = experiment / path
            copy.parent.mkdir(parents=True)
            copy.write_text(json.dumps(changed), encoding="utf8")
            with patch("registry.ROOT", experiment), patch("registry.blob_at", return_value=registry[path]["git_blob"]), patch("registry.subprocess.check_output", return_value=(ROOT / path).read_bytes()):
                with self.assertRaisesRegex(ValueError, "pin_reads_entry"):
                    published_record(registry[path])

    def test_shortening_an_intake_file_and_its_range_together_fails(self):
        graph = json.loads((ROOT / "computation_dag.json").read_bytes())
        rows = list(map(json.loads, (ROOT / graph["source_inventory"]).read_bytes().splitlines()))
        row = next(r for r in rows if "catalog_248" in r["scopes"] and r["line_count"] > 1)
        row.update(line_count=1, reviewed_ranges=[[1, 1]])
        with self.assertRaisesRegex(ValueError, "differs from frozen intake"):
            check_requested_readings(ROOT, graph, rows)

    def test_visible_checkout_binds_count_content_and_review(self):
        graph = json.loads((ROOT / "computation_dag.json").read_bytes())
        capture = graph["checkout_capture"]["research_relocation"]
        reviewed = {tuple(json.loads(line)) for line in
                    (ROOT / capture["visible_manifest"]).read_bytes().splitlines()}
        check_visible_capture(capture, reviewed, {})
        with self.assertRaisesRegex(ValueError, "path count"):
            check_visible_capture(dict(capture, visible_paths=1), reviewed, {})
        with self.assertRaisesRegex(ValueError, "digest"):
            check_visible_capture(dict(capture, visible_paths_and_digests_sha256="0" * 64), reviewed, {})
        reviewed.pop()
        with self.assertRaisesRegex(ValueError, "no reviewed content"):
            check_visible_capture(capture, reviewed, {})

    def test_cached_checkout_bytes_must_match_the_declared_git_origin(self):
        graph = json.loads((ROOT / "computation_dag.json").read_bytes())
        rows = list(map(json.loads, (ROOT / graph["checkout_inventory"]).read_bytes().splitlines()))
        row = next(r for r in rows if "bridge_commit" in r["paths"] and
                   r.get("git_source", {}).get("path") == "experiments/computation/.gitattributes")
        origin = row["git_source"]
        raw = revision_bytes({"source_root": str(ROOT.parents[3])}, origin["revision"], origin["path"])
        wrong = dict(row, git_source=dict(row["git_source"], path="experiments/computation/README.md"))
        with patch("checkout_sources.read", return_value=raw):
            check_source_bytes([row])
            with self.assertRaisesRegex(ValueError, "Git source differs"):
                check_source_bytes([wrong])
            with self.assertRaisesRegex(ValueError, "line count differs"):
                check_source_bytes([dict(row, line_count=1)])

    def test_only_repository_relative_paths(self):
        for invalid in ("../elsewhere", "/tmp/foo", "C:/elsewhere", "foo\\bar"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                relative(invalid)


if __name__ == "__main__":
    unittest.main()

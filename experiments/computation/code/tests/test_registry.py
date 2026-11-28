"""Regression controls for historical evidence and checkout-independent source identity."""
import json
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from custody import ROOT, relative
from registry import first_difference, published_record


class ReceiptValidation(unittest.TestCase):
    def test_changed_allowed_axiom_fails(self):
        path = "derivations/boundary_counts.json"
        registry = json.loads((ROOT / "code/claims.json").read_bytes())
        expected = published_record(registry[path])
        changed = json.loads(json.dumps(expected))
        decl = "ComputationReview.BoundaryCounts.pin_reads_entry"
        changed["native"]["lean_axioms"][decl] = []
        self.assertIn(decl, first_difference(expected, changed))
        with tempfile.TemporaryDirectory() as tmp:
            experiment = Path(tmp) / "experiments/computation"
            copy = experiment / path
            copy.parent.mkdir(parents=True)
            copy.write_text(json.dumps(changed), encoding="utf8")
            with patch("registry.ROOT", experiment), patch("registry.blob_at", return_value=registry[path]["git_blob"]), patch("registry.subprocess.check_output", return_value=(ROOT / path).read_bytes()):
                with self.assertRaisesRegex(ValueError, "pin_reads_entry"):
                    published_record(registry[path])

    def test_only_repository_relative_paths(self):
        for invalid in ("../elsewhere", "/tmp/foo", "C:/elsewhere", "foo\\bar"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                relative(invalid)


if __name__ == "__main__":
    unittest.main()

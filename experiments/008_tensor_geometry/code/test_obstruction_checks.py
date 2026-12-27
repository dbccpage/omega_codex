"""Regression checks for optional versus explicitly requested archive input."""

import contextlib
import io
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import obstruction_checks as checks


class ArchiveInputTests(unittest.TestCase):
    def audit(self, path):
        output = io.StringIO()
        with patch.dict(os.environ, {"DTA3_RESULTS": path}), \
                patch.object(checks, "FAILS", []), \
                contextlib.redirect_stdout(output):
            checks.d_archive()
            return list(checks.FAILS), output.getvalue()

    def test_unrequested_archive_is_skipped(self):
        failures, output = self.audit("")
        self.assertEqual(failures, [])
        self.assertIn("[SKIP]", output)

    def test_requested_missing_archive_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            failures, output = self.audit(str(Path(directory) / "missing.txt"))
        self.assertEqual(failures, ["D1 requested archive results are readable"])
        self.assertNotIn("[SKIP]", output)

    def test_requested_directory_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            failures, output = self.audit(directory)
        self.assertEqual(failures, ["D1 requested archive results are readable"])
        self.assertNotIn("[SKIP]", output)

    def test_malformed_archive_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "results.txt"
            path.write_text("no expected figures\n", encoding="utf-8")
            failures, output = self.audit(str(path))
        self.assertEqual(len(failures), 4)
        self.assertNotIn("[SKIP]", output)


if __name__ == "__main__":
    unittest.main()

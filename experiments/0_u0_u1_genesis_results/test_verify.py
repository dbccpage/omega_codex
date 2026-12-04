"""Regression checks for the offline results verifier."""
import json
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory
import unittest

from verify import verify


class ArchiveReviewTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "collection"
        copytree(Path(__file__).resolve().parent, self.root)
        self.index = self.root / "batch.json"

    def test_omitted_agent_cannot_hide_its_attempts(self):
        batch = json.loads(self.index.read_bytes())
        del batch["agents"]["fugu"]
        self.index.write_text(json.dumps(batch), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "receipt inventory mismatch"):
            verify(self.index)

    def test_omitted_question_cannot_hide_its_folder(self):
        batch = json.loads(self.index.read_bytes())
        del batch["prompts"]["07_mub-leaf"]
        self.index.write_text(json.dumps(batch), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "prompt folder inventory mismatch"):
            verify(self.index)

    def test_reject_truncated_chat_marked_complete(self):
        path = self.root / "01_mark-and-reader" / "receipts" / "nemotron-01.json"
        receipt = json.loads(path.read_bytes())
        self.assertEqual(receipt["state"], "completed")
        receipt["finish_reason"] = "length"
        path.write_text(json.dumps(receipt), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "successful completion"):
            verify(self.index)


if __name__ == "__main__":
    unittest.main()

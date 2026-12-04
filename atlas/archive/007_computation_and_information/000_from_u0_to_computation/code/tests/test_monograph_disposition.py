"""The monograph file register matches git ls-files and rejects bad roles."""

import hashlib
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import monograph_disposition as disposition


def _item(path: str, kind: str) -> dict:
    return {
        "path": path,
        "class": kind,
        "needs_review": False,
        "reason": "fixture",
        "duplicate_evidence": None,
    }


def _base_rows() -> list[dict]:
    return [
        _item(disposition.LIVE, "LIVE_MANUSCRIPT"),
        _item(disposition.HISTORICAL[0], "HISTORICAL_MANUSCRIPT"),
        _item(disposition.HISTORICAL[1], "HISTORICAL_MANUSCRIPT"),
        _item("atlas/archive/007_computation_and_information/000_from_u0_to_computation/note.md", "FROZEN_EVIDENCE"),
    ]


class MonographDisposition(unittest.TestCase):
    def test_register_matches_git_ls_files_and_the_classifier(self) -> None:
        tracked = disposition.git_ls_files()
        rows = disposition.load_register()
        self.assertEqual(disposition.check_rows(rows, tracked, disposition.REPO), [])
        self.assertGreaterEqual(len(tracked), 768)
        self.assertEqual(rows, [disposition.classify(path) for path in sorted(tracked)])
        audits = [row for row in rows if row["path"] in disposition.AXIOM_AUDITS]
        self.assertEqual(len(audits), 3)
        self.assertTrue(all(row["class"] == "CHECK" for row in audits))
        self.assertFalse(any(row["class"] == "DUPLICATE" for row in rows))
        papers = [row for row in rows if row["path"] in (disposition.LIVE, *disposition.HISTORICAL)]
        self.assertEqual(
            sorted((row["path"], row["class"]) for row in papers),
            sorted([
                (disposition.LIVE, "LIVE_MANUSCRIPT"),
                (disposition.HISTORICAL[0], "HISTORICAL_MANUSCRIPT"),
                (disposition.HISTORICAL[1], "HISTORICAL_MANUSCRIPT"),
            ]),
        )

    def test_second_live_manuscript_fails(self) -> None:
        rows = _base_rows()
        rows.append(_item("atlas/archive/007_computation_and_information/000_from_u0_to_computation/other/paper.md", "LIVE_MANUSCRIPT"))
        tracked = [row["path"] for row in rows]
        errors = disposition.check_rows(rows, tracked, None)
        self.assertTrue(any("paper.md set" in error for error in errors))
        self.assertTrue(any("live manuscript count" in error for error in errors))

    def test_missing_historical_manuscript_fails(self) -> None:
        rows = [row for row in _base_rows() if row["path"] != disposition.HISTORICAL[1]]
        tracked = [row["path"] for row in rows]
        errors = disposition.check_rows(rows, tracked, None)
        self.assertTrue(any(disposition.HISTORICAL[1] in error for error in errors))

    def test_duplicate_without_evidence_fails(self) -> None:
        rows = _base_rows()
        rows[-1]["class"] = "DUPLICATE"
        tracked = [row["path"] for row in rows]
        errors = disposition.check_rows(rows, tracked, None)
        self.assertTrue(any("DUPLICATE without evidence" in error for error in errors))

    def test_byte_identical_duplicate_passes_and_a_changed_byte_fails(self) -> None:
        payload = b"same-bytes"
        digest = hashlib.sha256(payload).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            canonical = root / "atlas/archive/007_computation_and_information/000_from_u0_to_computation/canonical.txt"
            copy = root / "atlas/archive/007_computation_and_information/000_from_u0_to_computation/copy.txt"
            canonical.parent.mkdir(parents=True)
            canonical.write_bytes(payload)
            copy.write_bytes(payload)
            rows = _base_rows()
            rows.append(_item("atlas/archive/007_computation_and_information/000_from_u0_to_computation/canonical.txt", "FROZEN_EVIDENCE"))
            rows.append(_item("atlas/archive/007_computation_and_information/000_from_u0_to_computation/copy.txt", "DUPLICATE"))
            rows[-1]["duplicate_evidence"] = {
                "kind": "byte_identity",
                "canonical_path": "atlas/archive/007_computation_and_information/000_from_u0_to_computation/canonical.txt",
                "sha256": digest,
            }
            tracked = [row["path"] for row in rows]
            self.assertEqual(disposition.check_rows(rows, tracked, root), [])
            copy.write_bytes(b"changed")
            errors = disposition.check_rows(rows, tracked, root)
            self.assertTrue(any("DUPLICATE without evidence" in error for error in errors))

    def test_supersession_record_passes_and_a_blank_record_fails(self) -> None:
        rows = _base_rows()
        rows[-1]["class"] = "DUPLICATE"
        rows[-1]["duplicate_evidence"] = {
            "kind": "supersession",
            "surviving_path": disposition.LIVE,
            "replaced_sha256": "ab" * 32,
        }
        tracked = [row["path"] for row in rows]
        self.assertEqual(disposition.check_rows(rows, tracked, None), [])
        rows[-1]["duplicate_evidence"] = {"kind": "supersession"}
        self.assertTrue(disposition.check_rows(rows, tracked, None))


if __name__ == "__main__":
    unittest.main()

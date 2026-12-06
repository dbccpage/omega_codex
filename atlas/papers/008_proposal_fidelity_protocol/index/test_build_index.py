"""Unit tests for the Atlas 008 indexer. They do not read the PFP deposit."""

from __future__ import annotations

import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

import build_index as index


def file_sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_result(code: int, stdout: str = "", stderr: str = "") -> subprocess.CompletedProcess[str]:
    return subprocess.CompletedProcess(["git"], code, stdout, stderr)


class IndexHelpers(unittest.TestCase):
    def test_source_view_rejects_a_non_dict(self) -> None:
        self.assertIsNone(index.source_view("atlas/x.md"))
        self.assertIsNone(index.source_view(["path", 3]))

    def test_match_view_falls_back_and_keeps_partial_evidence(self) -> None:
        self.assertIsNone(index.match_view(None))
        missing = index.match_view({"verdict": "gap", "nodes": [], "proposed_derivation_file": "dag/x.md"})
        self.assertEqual(missing["proposed_derivation"], "dag/x.md")
        self.assertIsNone(missing["partial_evidence"])
        present = index.match_view(
            {
                "verdict": "partial",
                "nodes": ["N"],
                "relation": "supports",
                "note": "shared",
                "proposed_derivation": "dag/kept.md",
                "proposed_derivation_file": "dag/ignored.md",
                "partial_evidence": {"nodes": ["E1", "E2"], "relation": "narrows", "note": "both"},
            }
        )
        self.assertEqual(present["proposed_derivation"], "dag/kept.md")
        self.assertEqual(present["note"], "shared")
        self.assertEqual(present["partial_evidence"]["nodes"], ["E1", "E2"])

    def test_gap_is_silent_when_the_counts_match(self) -> None:
        self.assertIsNone(index.gap("manuscripts", 38, 38))
        self.assertEqual(index.gap("manuscripts", 38, 37), {"item": "manuscripts", "proposal": 38, "measured": 37})

    def test_directory_filters(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "01_x").mkdir()
            (root / "000_ab").mkdir()
            (root / "notes").mkdir()
            (root / "wf").mkdir()
            (root / "wf50_repo_hygiene").mkdir()
            (root / "wfxx_no").mkdir()
            (root / "readme.md").write_text("x", encoding="utf-8")
            self.assertEqual(index.numbered_dirs(root), ["000_ab"])
            self.assertEqual(index.numbered_dirs(root / "missing"), [])
            self.assertEqual(index.workflow_dirs(root), ["wf50_repo_hygiene"])
            self.assertEqual(index.workflow_dirs(root / "missing"), [])

    def test_manuscript_passage_is_the_cited_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            deposit = root / "deposit"
            paper = deposit / "atlas" / "paper.md"
            paper.parent.mkdir(parents=True)
            paper.write_text("first\nThe cited sentence stays here.\nthird\n", encoding="utf-8")
            secret = root / "secret.txt"
            secret.write_text("outside the deposit\n", encoding="utf-8")
            source = {
                "path": "atlas/paper.md",
                "line": 2,
                "sha256": file_sha(paper),
                "kind": "manuscript",
            }
            self.assertEqual(index.manuscript_passage(deposit, source), "The cited sentence stays here.")
            self.assertIsNone(index.manuscript_passage(deposit, {**source, "kind": "claim_ledger"}))
            self.assertIsNone(index.manuscript_passage(deposit, "not-a-dict"))
            self.assertIsNone(index.manuscript_passage(deposit, {**source, "line": 9}))
            self.assertIsNone(index.manuscript_passage(deposit, {**source, "sha256": "b" * 64}))
            escaped = {
                "path": "../secret.txt",
                "line": 1,
                "sha256": file_sha(secret),
                "kind": "manuscript",
            }
            self.assertIsNone(index.manuscript_passage(deposit, escaped))
            absolute = {
                "path": str(secret),
                "line": 1,
                "sha256": file_sha(secret),
                "kind": "manuscript",
            }
            self.assertIsNone(index.manuscript_passage(deposit, absolute))

    def test_git_failure_is_not_a_commit(self) -> None:
        self.assertIsNone(index.command_text(git_result(1, stdout="cf1", stderr="fatal")))
        self.assertEqual(index.command_text(git_result(0, stdout="cf1bc8a\n")), "cf1bc8a")
        self.assertIsNone(index.command_text(git_result(0, stdout="  \n")))

    def test_write_keeps_sha_passage_and_a_gap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paper = root / "atlas" / "paper.md"
            paper.parent.mkdir(parents=True)
            paper.write_text("line one\n", encoding="utf-8")
            source = {"path": "atlas/paper.md", "line": 1, "sha256": file_sha(paper), "kind": "manuscript"}
            archive = [
                {
                    "atlas_id": "ATL-TEST-1",
                    "local_id": "L1",
                    "statement": "restatement, not the line",
                    "section": "S",
                    "status_text": "status prose",
                    "evidence_text": "ev",
                    "limit_text": "lim",
                    "other_text": "other",
                    "status": "stated",
                    "source": source,
                    "paper": "atlas/paper",
                    "dag_node": "N",
                    "match": {
                        "verdict": "partial",
                        "nodes": ["N"],
                        "relation": "supports",
                        "note": "note",
                        "partial_evidence": {"nodes": ["P1"]},
                    },
                }
            ]
            dag = [{"atlas_id": "DER-1", "statement": "dag row", "status_text": "open", "kind": "note", "paper": None, "dag_node": None, "area": "wdp"}]
            out = root / "out"
            out.mkdir()
            claims = [index.archive_claim(row, root) for row in archive]
            claims.extend(index.dag_claim(row) for row in dag)
            measured = {
                "manuscripts_in_ledger": 1,
                "ledger_entries": 1,
                "archive_claims": len(archive),
                "matched": 0,
                "partial": 1,
                "gap": 0,
                "research_workflows": 1,
                "match_file": {"gap": 1},
            }
            head_proc = git_result(1, stderr="fatal: not a git repository\n")
            gaps = index.assemble_gaps(measured, index.command_text(head_proc), head_proc.stderr.strip())
            document = {"claims": claims, "gaps": gaps}
            path = out / "claim_index.json"
            path.write_text(json.dumps(document), encoding="utf-8")
            loaded = json.loads(path.read_text(encoding="utf-8"))
            row = loaded["claims"][0]
            self.assertEqual(row["omega_correspondence"], "not_inferred")
            self.assertEqual(row["source"]["sha256"], source["sha256"])
            self.assertEqual(row["source"]["path"], "atlas/paper.md")
            self.assertEqual(row["source"]["line"], 1)
            self.assertEqual(row["source_passage"], "line one")
            self.assertNotEqual(row["source_passage"], row["statement"])
            self.assertEqual(row["section"], "S")
            self.assertEqual(row["status_text"], "status prose")
            self.assertEqual(row["evidence_text"], "ev")
            self.assertEqual(row["limit_text"], "lim")
            self.assertEqual(row["other_text"], "other")
            self.assertEqual(row["dependencies"]["note"], "note")
            self.assertEqual(row["dependencies"]["partial_evidence"]["nodes"], ["P1"])
            self.assertIsNone(loaded["claims"][1]["source"])
            items = {item["item"]: item for item in loaded["gaps"]}
            self.assertEqual(items["manuscripts"], {"item": "manuscripts", "proposal": 38, "measured": 1})
            self.assertEqual(items["match_file_vs_ledger"]["measured"], {"gap": 1})
            self.assertEqual(items["git_rev_parse"]["proposal"], "HEAD")
            self.assertEqual(items["git_rev_parse"]["measured"], "fatal: not a git repository")
            quiet = {
                "manuscripts_in_ledger": 38,
                "ledger_entries": 1558,
                "archive_claims": 607,
                "matched": 250,
                "partial": 99,
                "gap": 258,
                "research_workflows": 56,
                "match_file": {"matched": 250, "partial": 99, "gap": 258},
            }
            self.assertEqual(index.assemble_gaps(quiet, "cf1bc8a", ""), [])


if __name__ == "__main__":
    unittest.main()

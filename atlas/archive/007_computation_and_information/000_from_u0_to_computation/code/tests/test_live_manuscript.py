"""The live manuscript matches its ledger, and the two negative controls fail."""

import contextlib
import io
import json
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_live_manuscript as live

OPENING = (
    "Computation is foundational. From the two-ended floor upward, the cosmos proceeds by "
    "finite local rewrites of witnessed distinctions. That proceeding is a computation. "
    "It is not a machine added after the cosmos is already there, and it is not a status "
    "granted when a form is filled."
)
TAPE = (
    "A tape and a head are one priced computation, with a grammar and a supply of marks. "
    "They are not the foundation, and their absence is not the absence of computation."
)
EXPECTED = {f"CMP-G{index:02d}" for index in range(1, 23)} | {f"CMP-{index:03d}" for index in range(32)}


def _read(name: str) -> str:
    return (live.REPO / name).read_text(encoding="utf-8")


class LiveManuscript(unittest.TestCase):
    def test_live_ids_match_and_links_resolve(self) -> None:
        paper = _read(live.PAPER)
        ledger = _read(live.LEDGER)
        link_dir = (live.REPO / live.PAPER).parent
        self.assertEqual(live.check_texts(paper, ledger, link_dir), [])
        self.assertEqual(set(live.paper_ids(paper)), EXPECTED)
        rows = {row["id"]: row for row in live.ledger_rows(ledger)}
        self.assertEqual(set(rows), EXPECTED)
        self.assertEqual(rows["CMP-G06"]["section"], "1. How to read")
        self.assertEqual(rows["CMP-G06"]["status"], "RECORDED")
        self.assertIn("not a permanent census", rows["CMP-G06"]["limit"])
        self.assertEqual(rows["CMP-G07"]["section"], "2. A draft definition")
        self.assertEqual(rows["CMP-G07"]["status"], "RECORDED")
        self.assertIn("would not move a CMP node", rows["CMP-G07"]["limit"])
        self.assertEqual(rows["CMP-G08"]["section"], "3. Supplied U0, the witnessed step, naming, and a bit")
        self.assertEqual(rows["CMP-G08"]["status"], "RECORDED")
        self.assertIn("OWE-05 stays open", rows["CMP-G08"]["claim"])
        self.assertEqual(rows["CMP-G09"]["section"], "4. Rewrites and one interpreter")
        self.assertEqual(rows["CMP-G09"]["status"], "RECORDED")
        self.assertIn("does not close P versus NP", rows["CMP-G09"]["claim"])
        self.assertIn("stay separate", rows["CMP-G09"]["claim"])
        self.assertEqual(rows["CMP-G10"]["section"], "5. Cost, erasure, P and NP")
        self.assertEqual(rows["CMP-G10"]["status"], "RECORDED")
        self.assertIn("ordinary binary-tape question, stays open", rows["CMP-G10"]["claim"])
        self.assertIn("External comparisons do not decide it", rows["CMP-G10"]["claim"])
        self.assertEqual(rows["CMP-G11"]["section"], "6. What is being summed?")
        self.assertEqual(rows["CMP-G11"]["status"], "RECORDED")
        self.assertIn("yields 2 on the schedules and 1 on the class", rows["CMP-G11"]["claim"])
        self.assertEqual(rows["CMP-G12"]["section"], "7. Qubits as further terms")
        self.assertEqual(rows["CMP-G12"]["status"], "RECORDED")
        self.assertIn("CMP-024 and CMP-025 stay open", rows["CMP-G12"]["claim"])
        self.assertIn("quantum question stays open", rows["CMP-G12"]["claim"])
        self.assertEqual(rows["CMP-G13"]["section"], "8. Physical readout and the continuation loop")
        self.assertEqual(rows["CMP-G13"]["status"], "RECORDED")
        self.assertIn("The loop is not an agent", rows["CMP-G13"]["claim"])
        self.assertIn("does not report a physical observation", rows["CMP-G13"]["claim"])
        self.assertIn("CMP-026 and CMP-027 stay open", rows["CMP-G13"]["claim"])
        self.assertEqual(rows["CMP-G14"]["section"], "9. A short open question")
        self.assertEqual(rows["CMP-G14"]["status"], "RECORDED")
        self.assertIn("No theorem is written here", rows["CMP-G14"]["claim"])
        self.assertIn("Question 5 stays closed", rows["CMP-G14"]["limit"])
        self.assertEqual(rows["CMP-G15"]["section"], "10. Intelligence and ASI")
        self.assertEqual(rows["CMP-G15"]["status"], "RECORDED")
        self.assertIn("(1, 1/2)", rows["CMP-G15"]["claim"])
        self.assertIn("(1/2, 1)", rows["CMP-G15"]["claim"])
        self.assertIn(
            "This edition reports no system measured against the proposed human reference on the declared tasks and budgets.",
            rows["CMP-G15"]["claim"],
        )
        self.assertIn("not a permanent census", rows["CMP-G15"]["limit"])
        self.assertEqual(rows["CMP-G16"]["section"], "11. The node table")
        self.assertEqual(rows["CMP-G16"]["status"], "RECORDED")
        self.assertIn("does not change a status", rows["CMP-G16"]["claim"])
        self.assertIn("CMP-000 stays open", rows["CMP-G16"]["claim"])
        self.assertEqual(rows["CMP-G17"]["section"], "12. Support map and file guide")
        self.assertEqual(rows["CMP-G17"]["status"], "RECORDED")
        self.assertIn("not the whole book", rows["CMP-G17"]["claim"])
        self.assertIn("Chapter 14 records a register row this map does not join", rows["CMP-G17"]["limit"])
        self.assertNotIn("does not cite", rows["CMP-G17"]["limit"])
        self.assertEqual(rows["CMP-G18"]["section"], "13. What the support seed joins")
        self.assertEqual(rows["CMP-G18"]["status"], "RECORDED")
        self.assertIn("`p17`, `p23`, `p27`, and `p30`", rows["CMP-G18"]["claim"])
        self.assertIn("`OWE-51` stays open", rows["CMP-G18"]["claim"])
        self.assertIn("does not discharge a node", rows["CMP-G18"]["claim"])
        self.assertIn("not re-elaborated", rows["CMP-G18"]["limit"])
        self.assertIn("Chapter 14 records a register row this map does not join", rows["CMP-G18"]["limit"])
        self.assertIn("This chapter states no new theorem.", rows["CMP-G18"]["limit"])
        self.assertIn("Dropped ledger ids stay out", rows["CMP-G18"]["limit"])
        self.assertEqual(rows["CMP-G19"]["section"], "14. What the map leaves out")
        self.assertEqual(rows["CMP-G19"]["status"], "RECORDED")
        self.assertIn("absent from that column stays outside the map", rows["CMP-G19"]["claim"])
        self.assertIn("adds no support row", rows["CMP-G19"]["claim"])
        self.assertIn("not regenerated in that chapter", rows["CMP-G19"]["limit"])
        self.assertIn("Chapter 15 records one declaration the first verification table omitted", rows["CMP-G19"]["limit"])
        self.assertIn("`OWE-51` stays open", rows["CMP-G19"]["limit"])
        self.assertNotIn("later change", rows["CMP-G19"]["limit"])
        self.assertEqual(rows["CMP-G20"]["section"], "15. One declaration the audit already recorded")
        self.assertEqual(rows["CMP-G20"]["status"], "RECORDED")
        self.assertIn("swap2_schedule_vs_history_class_counts", rows["CMP-G20"]["claim"])
        self.assertIn("p32", rows["CMP-G20"]["claim"])
        self.assertIn("obstructed", rows["CMP-G20"]["claim"])
        self.assertIn("`CMP-018` through `CMP-022` stay open", rows["CMP-G20"]["claim"])
        self.assertIn("`OWE-51` stays open", rows["CMP-G20"]["claim"])
        self.assertIn("does not discharge a node", rows["CMP-G20"]["claim"])
        self.assertIn("did not re-elaborate the Lean file", rows["CMP-G20"]["limit"])
        self.assertIn("Chapter 16 records one more declaration that audit already stored", rows["CMP-G20"]["limit"])
        self.assertNotIn("later change", rows["CMP-G20"]["limit"])
        self.assertIn("This chapter states no new theorem.", rows["CMP-G20"]["limit"])
        self.assertEqual(rows["CMP-G21"]["section"], "16. One more declaration the audit already recorded")
        self.assertEqual(rows["CMP-G21"]["status"], "RECORDED")
        self.assertIn("fibre_descent_vs_fibre_aggregation", rows["CMP-G21"]["claim"])
        self.assertIn("p33", rows["CMP-G21"]["claim"])
        self.assertIn("obstructed", rows["CMP-G21"]["claim"])
        self.assertIn("`CMP-018` through `CMP-022` stay open", rows["CMP-G21"]["claim"])
        self.assertIn("`OWE-51` stays open", rows["CMP-G21"]["claim"])
        self.assertIn("does not discharge a node", rows["CMP-G21"]["claim"])
        self.assertIn("did not re-elaborate the Lean file", rows["CMP-G21"]["limit"])
        self.assertIn("Adding another is a later change", rows["CMP-G21"]["limit"])
        self.assertIn("This chapter states no new theorem.", rows["CMP-G21"]["limit"])
        self.assertEqual(rows["CMP-G22"]["section"], "7. Qubits as further terms")
        self.assertEqual(rows["CMP-G22"]["status"], "RECORDED")
        self.assertIn("order-2 frame potential 45", rows["CMP-G22"]["claim"])
        self.assertIn("defect on this ensemble is 9", rows["CMP-G22"]["claim"])
        self.assertIn("192/7", rows["CMP-G22"]["claim"])
        self.assertIn("does not establish that no quartet exists", rows["CMP-G22"]["claim"])
        self.assertIn("does not discharge CMP-023", rows["CMP-G22"]["limit"])
        self.assertIn("not a quartet census", rows["CMP-G22"]["limit"])
        self.assertIn("order-2 frame potential 45", paper)
        self.assertIn("defect on this ensemble is 9", paper)
        self.assertIn("does not establish that no quartet exists", paper)
        self.assertIn("does not discharge CMP-023, CMP-024, or CMP-025", paper)
        for index in range(32):
            self.assertEqual(rows[f"CMP-{index:03d}"]["status"], "OPEN")
        for index in range(1, 23):
            self.assertEqual(rows[f"CMP-G{index:02d}"]["status"], "RECORDED")
        self.assertIn(OPENING, paper)
        self.assertIn(TAPE, paper)
        self.assertIn("This edition does not answer them.", paper)
        self.assertIn("four-slot", paper)
        self.assertNotIn("776", paper)
        self.assertNotIn("admission", paper.lower())
        self.assertIn("## 8. Physical readout and the continuation loop", paper)
        self.assertIn("## 9. A short open question", paper)
        self.assertIn("## 10. Intelligence and ASI", paper)
        self.assertIn("## 11. The node table", paper)
        self.assertIn("## 12. Support map and file guide", paper)
        self.assertIn("## 13. What the support seed joins", paper)
        self.assertIn("## 14. What the map leaves out", paper)
        self.assertIn("## 15. One declaration the audit already recorded", paper)
        self.assertIn("## 16. One more declaration the audit already recorded", paper)
        self.assertIn("Chapters 1 through 16 are in this edition.", paper)
        self.assertNotIn("Chapters 1 through 15", paper)
        self.assertNotIn("Chapters 1 through 14", paper)
        chapter = paper.split("## 14. What the map leaves out", 1)[1].split("\n## 15.", 1)[0]
        comp = "atlas/archive/007_computation_and_information/000_from_u0_to_computation"
        support_rows = [
            json.loads(line)
            for line in (live.REPO / f"{comp}/monograph_support.jsonl").read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        register_rows = [
            json.loads(line)
            for line in (live.REPO / f"{comp}/monograph_disposition.jsonl").read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        by_path = {row["path"]: row["class"] for row in register_rows}
        expected_paths: list[str] = []
        rel_to_full: dict[str, str] = {}
        for row in support_rows:
            full_path = row["path"]
            relative = os.path.relpath(full_path, f"{comp}/papers").replace("\\", "/")
            if relative not in expected_paths:
                expected_paths.append(relative)
                rel_to_full[relative] = full_path
        for relative in expected_paths:
            self.assertIn(f"]({relative}). `{by_path[rel_to_full[relative]]}`.", chapter)
        links = re.findall(r"\]\(([^)]+)\)", chapter)
        witnesses = {
            "../monograph_support.jsonl",
            "../monograph_disposition.jsonl",
            "../code/monograph_support.py",
        }
        self.assertEqual(set(links) - witnesses, set(expected_paths))
        classes = {row["class"] for row in register_rows}
        self.assertNotIn("DUPLICATE", classes)
        self.assertNotIn("OUT_OF_TREE_RADAR", classes)
        self.assertIn("no `DUPLICATE` row and no `OUT_OF_TREE_RADAR` row", chapter)
        self.assertIn("adds no support row", chapter)
        self.assertNotIn("777", chapter)
        self.assertNotIn("101", chapter)
        chapter15 = paper.split("\n## 15. ", 1)[1].split("\n## 16.", 1)[0]
        self.assertIn("swap2_schedule_vs_history_class_counts", chapter15)
        self.assertIn("`p32` is obstructed", chapter15)
        self.assertIn("lean_axiom_audit.json", chapter15)
        self.assertIn("did not re-elaborate the Lean file", chapter15)
        self.assertIn("Chapter 16 records one more declaration", chapter15)
        self.assertNotIn("Adding another is a later change", chapter15)
        self.assertIn("HOST", chapter15)
        self.assertIn("RULES", chapter15)
        self.assertIn("COST", chapter15)
        for banned in ("101", "102", "777", "24-entry", "proved", "admission"):
            self.assertNotIn(banned, chapter15.lower())
        chapter16 = paper.split("\n## 16. ", 1)[1].split("\n## Statement", 1)[0]
        self.assertIn("fibre_descent_vs_fibre_aggregation", chapter16)
        self.assertIn("`p33` is obstructed", chapter16)
        self.assertIn("lean_axiom_audit.json", chapter16)
        self.assertIn("did not re-elaborate the Lean file", chapter16)
        self.assertIn("Adding another is a later change", chapter16)
        self.assertIn("HOST", chapter16)
        self.assertIn("ALGEBRA", chapter16)
        for banned in ("101", "102", "103", "777", "24-entry", "proved", "admission"):
            self.assertNotIn(banned, chapter16.lower())
        self.assertIn("neither open nor obstructed", paper)
        self.assertIn("`p17`, `p23`, `p27`, and `p30` stay open", paper)
        self.assertIn("`p10` neither; `p11` obstructed", paper)
        self.assertNotIn("does not cite every support row", paper)
        self.assertNotIn("proved", paper.lower())
        self.assertIn("not the whole book", paper)
        self.assertIn("stay appendices", paper)
        self.assertIn("This chapter states no new theorem.", paper)
        self.assertIn("string theory", paper.lower())
        self.assertIn("m-theory", paper.lower())
        self.assertIn("No theorem is written here.", paper)
        self.assertIn("The loop is not an agent.", paper)
        self.assertIn("cmp-027.md) stay open", paper)
        self.assertIn("does not report a physical observation", paper)
        self.assertIn("(1, 1/2)", paper)
        self.assertIn("(1/2, 1)", paper)
        self.assertIn(
            "This edition reports no system measured against the proposed human reference on the declared tasks and budgets.",
            paper,
        )
        self.assertNotIn("nothing in the repository is an asi", paper.lower())
        self.assertIn("OWE-05` stays open", paper)
        self.assertIn("does not close P versus NP", paper)
        self.assertIn("ordinary binary-tape question, stays open", paper)
        self.assertIn("erasing a polynomially bounded second end", paper)
        self.assertIn("swap2_schedule_vs_history_class_counts", paper)
        self.assertIn("signed_and_gi_cancellation_break_support", paper)
        self.assertIn("does not answer what a quantum computation is", paper)
        self.assertIn("cmp-025.md) stay open", paper)
        self.assertNotIn("P = NP", paper)
        self.assertNotIn("P ≠ NP", paper)
        checker = Path(live.__file__).read_text(encoding="utf-8")
        self.assertNotIn("from_u0_to_computation_paper.md", checker)
        self.assertNotIn("witnessed_difference_erasure_paper.md", checker)
        for name in (live.PAPER, live.LEDGER):
            raw = (live.REPO / name).read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
            self.assertNotIn(b"\r", raw)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = live.main([])
        self.assertEqual(code, 0)
        self.assertEqual(buf.getvalue().strip(), live.REPORT.format(count=54))

    def test_open_node_marked_recorded_fails(self) -> None:
        paper = _read(live.PAPER)
        ledger = _read(live.LEDGER)
        flipped = ledger.replace(
            "| `CMP-000` | Node table | Formal host and checks. | `OPEN` |",
            "| `CMP-000` | Node table | Formal host and checks. | `RECORDED` |",
            1,
        )
        self.assertNotEqual(flipped, ledger)
        errors = live.check_texts(paper, flipped, None)
        self.assertTrue(any("CMP-000" in error and "OPEN" in error for error in errors))

    def test_paper_id_absent_from_the_ledger_fails(self) -> None:
        paper = _read(live.PAPER) + "\n`CMP-G99`\n"
        ledger = _read(live.LEDGER)
        errors = live.check_texts(paper, ledger, None)
        self.assertTrue(any("CMP-G99" in error and "absent from the ledger" in error for error in errors))

    def test_recorded_row_marked_open_fails(self) -> None:
        paper = _read(live.PAPER)
        lines: list[str] = []
        for line in _read(live.LEDGER).splitlines(keepends=True):
            if line.startswith("| `CMP-G06` |"):
                line = line.replace("| `RECORDED` |", "| `OPEN` |", 1)
            lines.append(line)
        errors = live.check_texts(paper, "".join(lines), None)
        self.assertTrue(any("CMP-G06" in error and "RECORDED" in error for error in errors))

    def test_missing_relative_link_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            errors = live.check_links("[missing](missing-file.md)", Path(tmp))
        self.assertEqual(errors, ["missing relative link missing-file.md"])


if __name__ == "__main__":
    unittest.main()

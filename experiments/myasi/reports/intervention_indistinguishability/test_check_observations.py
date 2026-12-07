"""Focused regression tests for the document-structure checker in check_observations.py.

Tests:
1. Current valid proposer/opposer/decider documents pass.
2. Removing each individual required heading fails and names the missing heading.
3. Removing the entire Definitions section fails (the exact review false positive).
4. Moving any definition after ## Inference fails.
5. Swapping the order of definitions fails.
6. Removing ## Best attempt from opposer.md fails cleanly without crashing.
7. End-to-end payload build succeeds and includes both the fixed-evidence illustration
   and the finite lamp-and-button experimental counterexample.
"""

from __future__ import annotations

import re
import unittest
from pathlib import Path

import check_observations as co

HERE = Path(__file__).resolve().parent


def _read(name: str) -> str:
    return (HERE / name).read_text(encoding="utf-8")


class DocumentStructureCheckerTests(unittest.TestCase):
    def setUp(self) -> None:
        self.proposer = _read("proposer.md")
        self.opposer = _read("opposer.md")
        self.decider = _read("decider.md")

    def test_valid_current_documents_pass(self) -> None:
        report = co.check_document_structure(self.proposer, self.opposer, self.decider)
        self.assertTrue(report["passed"], msg=report["errors"])
        self.assertEqual(report["check_kind"], "document_structure_check")
        self.assertFalse(report["semantic_proof_checker"])
        self.assertEqual(report["proposer_structure"]["missing_headings"], [])
        self.assertEqual(report["proposer_structure"]["order_errors"], [])

    def test_removing_each_required_heading_fails_with_clear_message(self) -> None:
        for heading in co.EXPECTED_PROPOSER_HEADINGS:
            with self.subTest(removed_heading=heading):
                mutated = "\n".join(
                    line
                    for line in self.proposer.splitlines()
                    if line.strip() != heading
                )
                result = co.check_proposer_document_structure(mutated)
                self.assertFalse(result["passed"])
                self.assertIn(heading, result["missing_headings"])

                full = co.check_document_structure(mutated, self.opposer, self.decider)
                self.assertFalse(full["passed"])
                self.assertTrue(
                    any(heading in err for err in full["errors"]),
                    msg=f"Expected missing heading '{heading}' in errors: {full['errors']}",
                )

    def test_removing_entire_definitions_section_fails(self) -> None:
        # Exact scenario reproduced in the review of PR #1052.
        mutated = re.sub(
            r"## Definitions.*?(?=## Premise)", "", self.proposer, flags=re.DOTALL
        )
        self.assertNotIn("## Definitions", mutated)
        self.assertIn("## Premise", mutated)
        self.assertIn("## Inference", mutated)

        result = co.check_proposer_document_structure(mutated)
        self.assertFalse(result["passed"])
        for heading in co.EXPECTED_PROPOSER_HEADINGS[:5]:
            self.assertIn(heading, result["missing_headings"])

        full = co.check_document_structure(mutated, self.opposer, self.decider)
        self.assertFalse(full["passed"])

    def test_moving_definition_after_inference_fails(self) -> None:
        for def_heading in (
            "### 1. Candidate",
            "### 2. Total admitted evidence",
            "### 3. Permitted intervention",
            "### 4. Resulting observation",
        ):
            with self.subTest(moved_heading=def_heading):
                lines = [
                    line
                    for line in self.proposer.splitlines()
                    if line.strip() != def_heading
                ]
                mutated = "\n".join(lines) + f"\n\n{def_heading}\nMoved body.\n"
                result = co.check_proposer_document_structure(mutated)
                self.assertFalse(result["passed"])
                self.assertEqual(result["missing_headings"], [])
                self.assertTrue(len(result["order_errors"]) > 0)

    def test_swapping_definition_order_fails(self) -> None:
        mutated = self.proposer.replace(
            "### 2. Total admitted evidence", "__TEMP_H2__"
        ).replace(
            "### 3. Permitted intervention", "### 2. Total admitted evidence"
        ).replace(
            "__TEMP_H2__", "### 3. Permitted intervention"
        )
        result = co.check_proposer_document_structure(mutated)
        self.assertFalse(result["passed"])
        self.assertEqual(result["missing_headings"], [])
        self.assertTrue(len(result["order_errors"]) > 0)

    def test_missing_opposer_best_attempt_heading_fails_cleanly(self) -> None:
        mutated_opposer = self.opposer.replace("## Best attempt", "## Summary")
        report = co.check_document_structure(
            self.proposer, mutated_opposer, self.decider
        )
        self.assertFalse(report["passed"])
        self.assertFalse(report["checks"]["opposer_has_best_attempt_heading"])

    def test_duplicate_heading_fails(self) -> None:
        for heading in ("## Definitions", "### 1. Candidate"):
            with self.subTest(duplicate_heading=heading):
                mutated = self.proposer + f"\n\n{heading}\nDuplicate section.\n"
                result = co.check_proposer_document_structure(mutated)
                self.assertFalse(result["passed"])
                self.assertIn(heading, result["duplicate_headings"])
                self.assertGreater(len(result["duplicate_headings"][heading]), 1)

                full = co.check_document_structure(
                    mutated, self.opposer, self.decider
                )
                self.assertFalse(full["passed"])
                self.assertFalse(full["checks"]["proposer_no_duplicate_headings"])

    def test_end_to_end_payload_and_lamp_counterexample(self) -> None:
        payload = co.build_payload(self.proposer, self.opposer, self.decider)
        self.assertEqual(
            payload["theorem_name"], "fixed_evidence_postprocessing_invariance"
        )
        lamp = payload["experimental_device_counterexample"]
        self.assertTrue(lamp["equal_initial_reports"])
        self.assertEqual(lamp["same_evidence_dependent_action"], "press_button")
        self.assertTrue(lamp["observations_differ_between_wired_and_unwired"])
        self.assertTrue(lamp["wired_target_recovered"])
        self.assertEqual(lamp["candidate_identity_still_unresolved_pair"], ["W0", "W1"])


if __name__ == "__main__":
    unittest.main()

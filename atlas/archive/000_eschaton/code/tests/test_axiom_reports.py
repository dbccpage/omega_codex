"""The report compiler must consume complete, possibly wrapped Lean output."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from replay import check_axiom_reports, compile_module


class AxiomReports(unittest.TestCase):
    def test_wrapped_allowed_and_zero_reports(self):
        output = ("'Probe.allowed' depends on axioms:\r\n  [propext,\r\n"
                  "   Classical.choice,\n   Quot.sound]\n"
                  "'Probe.zero' does not depend on any axioms\n")
        check_axiom_reports(output, {"Probe.allowed", "Probe.zero"})
        check_axiom_reports(output)

    def test_forbidden_wrapped_report_rejected_by_compiler(self):
        output = ("'Eschaton.History.first_lost' does not depend on any axioms\n"
                  "'Eschaton.History.doubled_descends' depends on axioms: [propext,\n Forbidden.two]")
        completed = subprocess.CompletedProcess([], 0, stdout=output, stderr="")
        with tempfile.TemporaryDirectory() as temp, patch("replay.subprocess.run", return_value=completed):
            with self.assertRaisesRegex(RuntimeError, "Forbidden.two"):
                compile_module(Path(temp), "History", Path(temp), "test-pin", report=True)

    def test_incomplete_or_unrecognized_output_rejected(self):
        for output in ("'P' depends on axioms: [propext,\n Classical.choice",
                       "'P' depends on axioms: [propext, ]",
                       "'P' depends on axioms: [propext] unexpected",
                       "'P' reports axioms: [propext]",
                       "'P' does not depend on any axioms\nunparsed diagnostic"):
            with self.subTest(output=output), self.assertRaises(RuntimeError):
                check_axiom_reports(output, {"P"})

    def test_missing_duplicate_and_unexpected_declarations_rejected(self):
        zero = "'P' does not depend on any axioms"
        for output, expected in (("", {"P"}), (zero, {"P", "Q"}),
                                 (zero + "\n" + zero, {"P"}), (zero, {"Q"})):
            with self.subTest(output=output, expected=expected), self.assertRaises(RuntimeError):
                check_axiom_reports(output, expected)

"""Unit tests for Republication Checklist Integrity Gate and CI/CD integration.

AuthorityEffect: None.
"""

from __future__ import annotations

import io
import json
import unittest
from unittest.mock import patch

from anomalon.omega_engine.operations.frontend.cli.local_ci_cli import build_parser, main as cli_main
from anomalon.omega_engine.operations.controllers.cicd_controller import (
    CicdController,
)
from anomalon.omega_engine.operations.infrastructure.cicd.codex_research_root import (
    CODEX_RESEARCH_PACKAGE_ABSENT,
    codex_research_package,
)
from anomalon.omega_engine.operations.use_cases.cicd.republication_checklist_gate import (
    ChecklistGateReceipt,
    evaluate_checklist_gate,
    main as gate_main,
)


class TestRepublicationChecklistGate(unittest.TestCase):
    """Verifies that the republication checklist gate runs deterministically."""

    def setUp(self) -> None:
        if codex_research_package() is None:
            self.skipTest("paper authoring package is not present; manuscripts live at atlas/papers")

    def test_evaluate_checklist_gate_canonical_pass(self) -> None:
        receipt = evaluate_checklist_gate()
        self.assertIsInstance(receipt, ChecklistGateReceipt)
        self.assertEqual(receipt.status, "PASS")
        self.assertEqual(receipt.authority_effect, "None")
        self.assertEqual(receipt.total_channels, 9)
        self.assertEqual(receipt.total_checks, 52)
        self.assertTrue(receipt.parity_verified)
        self.assertTrue(receipt.runtime_binding_verified)
        self.assertEqual(len(receipt.errors), 0)

    def test_cicd_controller_method(self) -> None:
        controller = CicdController()
        result = controller.run_republication_checklist_gate()
        self.assertIsInstance(result, dict)
        self.assertEqual(result.get("status"), "PASS")
        self.assertEqual(result.get("total_checks"), 52)
        self.assertEqual(result.get("total_channels"), 9)
        self.assertTrue(result.get("parity_verified"))

    def test_gate_main_entrypoint(self) -> None:
        exit_code = gate_main(["--quiet"])
        self.assertEqual(exit_code, 0)

    def test_gate_main_json_entrypoint(self) -> None:
        stdout_buf = io.StringIO()
        with patch("sys.stdout", stdout_buf):
            exit_code = gate_main(["--json"])
        self.assertEqual(exit_code, 0)
        payload = json.loads(stdout_buf.getvalue())
        self.assertEqual(payload["status"], "PASS")
        self.assertEqual(payload["total_checks"], 52)

    def test_local_ci_cli_optional_flag(self) -> None:
        parser = build_parser()
        args = parser.parse_args(["--checklist-gate"])
        self.assertTrue(args.checklist_gate)

        stdout_buf = io.StringIO()
        with patch("sys.stdout", stdout_buf):
            exit_code = cli_main(["--checklist-gate"])
        self.assertEqual(exit_code, 0)
        self.assertIn("OECICD OPTIONAL GATE: REPUBLICATION CHECKLIST", stdout_buf.getvalue())
        self.assertIn("Status               : ✅ PASS", stdout_buf.getvalue())

    def test_local_ci_cli_optional_flag_json(self) -> None:
        stdout_buf = io.StringIO()
        with patch("sys.stdout", stdout_buf):
            exit_code = cli_main(["--checklist-gate", "--json"])
        self.assertEqual(exit_code, 0)
        payload = json.loads(stdout_buf.getvalue())
        self.assertEqual(payload["status"], "PASS")
        self.assertEqual(payload["total_checks"], 52)


class TestRepublicationChecklistGateAbsent(unittest.TestCase):
    def test_missing_codex_package_fails_closed(self) -> None:
        with patch(
            "anomalon.omega_engine.operations.use_cases.cicd.republication_checklist_gate.codex_research_package",
            return_value=None,
        ):
            receipt = evaluate_checklist_gate()
        self.assertEqual(receipt.status, "FAIL")
        self.assertIn(CODEX_RESEARCH_PACKAGE_ABSENT, receipt.errors)


if __name__ == "__main__":
    unittest.main()

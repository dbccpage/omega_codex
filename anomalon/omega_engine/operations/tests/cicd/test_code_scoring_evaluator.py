"""Unit tests for Code Scoring Evaluator & Gate and CI/CD integration.

AuthorityEffect: None.
"""

from __future__ import annotations

import io
import json
import unittest
from pathlib import Path
from unittest.mock import patch

from anomalon.omega_engine.operations.controllers.cicd_controller import (
    CicdController,
)
from anomalon.omega_engine.operations.frontend.cli.local_ci_cli import build_parser
from anomalon.omega_engine.operations.frontend.cli.local_ci_cli import main as cli_main
from anomalon.omega_engine.operations.use_cases.cicd.code_scoring_evaluator import (
    CodeScoringReceipt,
    evaluate_scoring_rubric,
)
from anomalon.omega_engine.operations.use_cases.cicd.code_scoring_evaluator import (
    main as gate_main,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


class TestCodeScoringEvaluator(unittest.TestCase):
    """Verifies that the code scoring evaluator runs deterministically across languages."""

    def test_evaluate_scoring_rubric_standby_default(self) -> None:
        receipt = evaluate_scoring_rubric(
            target_paths=[REPO_ROOT / "SCORING.md"],
            enforced=False,
        )
        self.assertIsInstance(receipt, CodeScoringReceipt)
        self.assertEqual(receipt.gate_name, "code_scoring_evaluator_v1")
        self.assertEqual(receipt.operational_status, "STANDBY_OFF")
        self.assertFalse(receipt.enforced)
        self.assertEqual(receipt.status, "PASS")
        self.assertEqual(receipt.authority_effect, "None")
        self.assertEqual(receipt.files_evaluated, 1)
        self.assertEqual(len(receipt.records), 1)

    def test_evaluate_scoring_rubric_enforced_fail(self) -> None:
        receipt = evaluate_scoring_rubric(
            target_paths=[REPO_ROOT / "SCORING.md"],
            enforced=True,
            min_required_grade="A",
        )
        self.assertEqual(receipt.operational_status, "ENFORCED")
        self.assertTrue(receipt.enforced)
        self.assertEqual(receipt.status, "FAIL")

    def test_cicd_controller_method(self) -> None:
        controller = CicdController()
        result = controller.run_code_scoring_evaluator(
            paths=[REPO_ROOT / "SCORING.md"],
            enforce=False,
        )
        self.assertIsInstance(result, dict)
        self.assertEqual(result.get("status"), "PASS")
        self.assertEqual(result.get("operational_status"), "STANDBY_OFF")
        self.assertEqual(result.get("files_evaluated"), 1)

    def test_gate_main_entrypoint(self) -> None:
        exit_code = gate_main([str(REPO_ROOT / "SCORING.md")])
        self.assertEqual(exit_code, 0)

    def test_gate_main_json_entrypoint(self) -> None:
        stdout_buf = io.StringIO()
        with patch("sys.stdout", stdout_buf):
            exit_code = gate_main(["--json", str(REPO_ROOT / "SCORING.md")])
        self.assertEqual(exit_code, 0)
        payload = json.loads(stdout_buf.getvalue())
        self.assertEqual(payload["status"], "PASS")
        self.assertEqual(payload["operational_status"], "STANDBY_OFF")
        self.assertEqual(payload["files_evaluated"], 1)

    def test_local_ci_cli_optional_flag(self) -> None:
        parser = build_parser()
        args = parser.parse_args(["--code-scoring-gate"])
        self.assertTrue(args.code_scoring_gate)

        stdout_buf = io.StringIO()
        with patch("sys.stdout", stdout_buf):
            exit_code = cli_main(["--code-scoring-gate"])
        self.assertEqual(exit_code, 0)
        out = stdout_buf.getvalue()
        self.assertIn("OECICD OPTIONAL GATE: CODE SCORING RUBRIC", out)
        self.assertIn("Status               : ✅ PASS", out)
        self.assertIn("Operational Mode     : STANDBY_OFF", out)

    def test_local_ci_cli_optional_flag_json(self) -> None:
        stdout_buf = io.StringIO()
        with patch("sys.stdout", stdout_buf):
            exit_code = cli_main(["--code-scoring-gate", "--json"])
        self.assertEqual(exit_code, 0)
        payload = json.loads(stdout_buf.getvalue())
        self.assertEqual(payload["status"], "PASS")
        self.assertEqual(payload["operational_status"], "STANDBY_OFF")

    def test_v2_schema_validation_and_profiles(self) -> None:
        receipt = evaluate_scoring_rubric(
            target_paths=[REPO_ROOT / "SCORING.md"],
            enforced=False,
            validate_schema=True,
        )
        self.assertTrue(receipt.schema_validation_passed)
        self.assertEqual(len(receipt.validation_errors), 0)
        self.assertEqual(receipt.schema_version, "2.0.0")

        record = receipt.records[0]
        self.assertEqual(record["schema_version"], "2.0.0")
        self.assertEqual(record["profile"], "Non-Numeric")
        self.assertIn("artifact", record)
        self.assertEqual(len(record["artifact"]["sha256"]), 64)
        self.assertIn("G1", record["gates"])
        self.assertIn("G2", record["gates"])
        self.assertIn("G3", record["gates"])
        self.assertIn("G4", record["gates"])
        self.assertIn("G5", record["gates"])


if __name__ == "__main__":
    unittest.main()


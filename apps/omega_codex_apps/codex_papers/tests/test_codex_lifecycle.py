"""Check the edition lifecycle from the Codex CLI."""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from omega_engine_applications.omega_codex_apps.codex_papers.controllers.codex_cli import main
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules.symbol_game_host import HOST_VARIABLE
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_review.stages.models import StageResult


class EditionLifecycleTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="codex-edition-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.paper = self.root / "paper package"
        self.paper.mkdir()
        self.monograph = self.paper / "paper.md"
        self.monograph.write_text("# Fixture Paper\n", encoding="utf-8")

    def cli(self, command, *args):
        output = io.StringIO()
        errors = io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(errors):
            status = main(["edition", command, "--paper-path", str(self.paper), *map(str, args)])
        return status, output.getvalue(), errors.getvalue()

    def test_malformed_rebuild_blocks_release_preparation(self):
        status, stdout, _ = self.cli("rebuild")
        self.assertEqual(status, 1)
        self.assertIn("Missing TeX source", " ".join(json.loads(stdout)["errors"]))
        status, stdout, _ = self.cli("publish")
        self.assertEqual(status, 1)
        receipt = json.loads(stdout)
        self.assertEqual(receipt["status"], "BLOCKED")
        self.assertNotIn("promotion_firewall", receipt)

    def test_existing_receipt_cannot_be_overwritten(self):
        existing = self.root / "prior.json"
        existing.write_bytes(b"previous receipt")
        status, _, errors = self.cli("republication-gate", "--output", existing)
        self.assertEqual(status, 1)
        self.assertIn("Choose a new receipt path", errors)
        self.assertEqual(existing.read_bytes(), b"previous receipt")

    def test_passing_rebuild_and_gate_prepare_local_author_receipt(self):
        receipt = self.root / "author.json"
        with (
            patch("omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_edition.cli.rebuild_package",
                  return_value={"success": True}),
            patch("omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_review.stages.stages_4_to_gate.run_republication_gate",
                  return_value=StageResult(99, "republication_gate", "PASS")),
        ):
            status, _, errors = self.cli("publish", "--output", receipt)
        self.assertEqual(status, 0, errors)
        result = json.loads(receipt.read_text(encoding="utf-8"))
        self.assertEqual(result["promotion_firewall"], "READY_FOR_AUTHOR_SIGN_OFF")
        self.assertEqual(result["authority_effect"], "None")

    @unittest.skipUnless(os.environ.get(HOST_VARIABLE), "Prebuilt Anomalon engine is required")
    def test_real_local_review_and_republication_refuse_incomplete_package(self):
        receipt = self.root / "review.json"
        status, _, _ = self.cli("verify", "--output", receipt)
        self.assertEqual(status, 1)
        review = json.loads(receipt.read_text(encoding="utf-8"))
        self.assertEqual(review["overall_status"], "NEEDS_REVISION")
        self.assertEqual([stage["stage_index"] for stage in review["stages"]], list(range(7)))
        self.assertGreater(review["stages"][0]["details"]["typed_gate_rules"]["rules_evaluated"], 0)
        self.assertIn("old_man_report", review["stages"][1]["details"])

        status, stdout, _ = self.cli("republication-gate")
        self.assertEqual(status, 1)
        gate = json.loads(stdout)
        self.assertEqual(gate["status"], "BLOCKED")
        self.assertEqual(len(gate["details"]["checks"]), 52)

    def test_woland_command_returns_native_deliberation_status(self):
        runtime = self.root / "runtime"
        package = runtime / "omega_engine_research_papers"
        package.mkdir(parents=True)
        (package / "__main__.py").touch()
        out = self.root / "woland.json"
        result = {"status": "DIALETHEIC_TENSION", "unresolved_objections": ["example"]}
        with patch("omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_edition.cli.subprocess.run") as run:
            run.return_value = subprocess.CompletedProcess([], 0, json.dumps(result).encode("utf-8"))
            status, _, _ = self.cli(
                "swarm-review", "--runtime-root", runtime, "--runtime-python", sys.executable, "--output", out,
            )
        self.assertEqual(status, 1)
        command = run.call_args.args[0]
        self.assertIn("run-swarm", command)
        self.assertIn(str(self.monograph.resolve()), command)
        self.assertEqual(run.call_args.kwargs["cwd"], runtime.resolve())
        self.assertEqual(json.loads(out.read_text(encoding="utf-8")), result)


if __name__ == "__main__":
    unittest.main()

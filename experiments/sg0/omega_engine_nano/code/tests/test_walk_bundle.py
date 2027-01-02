"""Unit tests for omega_engine_nano.code.walk_bundle."""
from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import yaml

from omega_engine_nano.code.walk_bundle import (
    ARTIFACT_KEYS_9,
    ARTIFACT_KEYS_11,
    DdcStep,
    TapeRuleViolation,
    UtsEntry,
    WALK_CATEGORIES,
    WalkArtifact,
    emit_lean_obligations,
    ensure_walk_folders,
    validate_ddc_tape,
    write_artifact_json,
    write_ddc_tape,
    write_prompt_yaml,
    write_response_yaml,
    write_uns_markdown,
    write_uts_trace,
)


class WalkBundleTests(unittest.TestCase):
    def test_ddc_tape_validation_positive_and_negative(self) -> None:
        self.assertEqual(validate_ddc_tape(["C", "R", "E", "I", "T"]), ("C", "R", "E", "I", "T"))
        self.assertEqual(validate_ddc_tape(["C", "R", "M", "C", "E", "T"]), ("C", "R", "M", "C", "E", "T"))
        self.assertEqual(validate_ddc_tape(["C", "Lambda", "T"]), ("C", "Λ", "T"))
        with self.assertRaises(TapeRuleViolation) as ctx:
            validate_ddc_tape([])
        self.assertEqual(ctx.exception.code, "EmptyTape")
        with self.assertRaises(TapeRuleViolation) as ctx:
            validate_ddc_tape(["C", "P", "T"])
        self.assertEqual(ctx.exception.code, "UnknownLetter")
        with self.assertRaises(TapeRuleViolation) as ctx:
            validate_ddc_tape(["C", "T", "E"])
        self.assertEqual(ctx.exception.code, "LetterAfterTerminal")
        with self.assertRaises(TapeRuleViolation) as ctx:
            validate_ddc_tape(["C", "M", "E"])
        self.assertEqual(ctx.exception.code, "RefusalAbsorbing")

    def test_full_bundle_folders_yaml_json_tapes_and_lean_scaffold(self) -> None:
        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "bundle"
            paths = ensure_walk_folders(root, with_lean=True)
            for cat in WALK_CATEGORIES:
                self.assertTrue((root / cat).is_dir(), cat)
            self.assertTrue(paths["lean4"].is_dir())

            p_body = "Line 1\nLine 2"
            p_path, p_sha = write_prompt_yaml(
                paths["prompts"], "t_prompt_001.yaml",
                step="T-001", sources=["src.txt"], prompt=p_body,
            )
            p_loaded = yaml.safe_load(p_path.read_text(encoding="utf-8"))
            self.assertEqual(p_loaded["sha256"], hashlib.sha256(p_body.encode("utf-8")).hexdigest())
            self.assertEqual(p_loaded["sha256"], p_sha)

            r_body = "Response body"
            r_path, r_sha = write_response_yaml(
                paths["responses"], "t_response_001.yaml",
                prompt_sha256=p_sha, prompt_file="t_prompt_001.yaml",
                step="T-001", role="operad", source="src.md", finish="stop",
                checks={"status": "pass"}, response=r_body,
            )
            r_loaded = yaml.safe_load(r_path.read_text(encoding="utf-8"))
            self.assertEqual(r_loaded["sha256"], r_sha)
            self.assertEqual(r_loaded["prompt_sha256"], p_sha)

            ab = WalkArtifact(
                category="antibodies", name="AB-TEST", kind="antibody",
                prompt_sha256=p_sha, prompt_file="t_prompt_001.yaml",
                fk_basis="test", step="T-001", source="src.md",
                scope="Test scope", evidence="Test evidence", open_obligations="Open",
            )
            ab_path = write_artifact_json(root, "t", ab)
            ab_json = json.loads(ab_path.read_text(encoding="utf-8"))
            self.assertEqual(tuple(ab_json.keys()), ARTIFACT_KEYS_9)

            rl = WalkArtifact(
                category="rules", name="RULE-TEST", kind="rule", dual="ANTIRULE-TEST",
                prompt_sha256=p_sha, prompt_file="t_prompt_001.yaml",
                fk_basis="test", step="T-001", source="src.md",
                scope="Rule scope", evidence="Rule evidence", open_obligations="Open",
            )
            rl_path = write_artifact_json(root, "t", rl)
            rl_json = json.loads(rl_path.read_text(encoding="utf-8"))
            self.assertEqual(tuple(rl_json.keys()), ARTIFACT_KEYS_11)
            self.assertEqual(rl_json["dual"], "ANTIRULE-TEST")

            ddc_steps = [
                DdcStep("C", "ctx", None, 1, "run1", "context"),
                DdcStep("R", "res", None, 1, "run1", "project"),
                DdcStep("E", "rep", "ok", 1, "run1", "repair"),
                DdcStep("T", "end", None, 1, "run1", "terminalize"),
            ]
            write_ddc_tape(root / "ddc.jsonl", ddc_steps)
            ddc_rows = [json.loads(ln) for ln in (root / "ddc.jsonl").read_text(encoding="utf-8").splitlines()]
            self.assertEqual([r["letter"] for r in ddc_rows], ["C", "R", "E", "T"])
            self.assertEqual(ddc_rows[0]["authority_effect"], "None")

            uts_entry = UtsEntry(
                run_id="run1", model="test-model", prompt_text=p_body, response_text=r_body,
                verdict="answered", reason="ok", step=1, basin="operad",
                host_check="checked", ddc_letters=("C", "R", "E", "T"),
            )
            write_uts_trace(root / "uts.jsonl", [uts_entry])
            uts_row = json.loads((root / "uts.jsonl").read_text(encoding="utf-8").strip())
            self.assertIsNone(uts_row["perception"])
            self.assertIsNone(uts_row["sbe"])
            self.assertEqual(uts_row["verdict"]["verdict"], "answered")

            write_uns_markdown(
                root / "uns.md", run_id="run1", title="Test Walk",
                prompt_text=p_body, response_text=r_body, ddc_steps=ddc_steps,
                uts_entries=[uts_entry], artifacts=[ab, rl], model="test-model", verdict="answered",
            )
            uns = (root / "uns.md").read_text(encoding="utf-8")
            for act in ("Act I:", "Act II:", "Act III:", "Act IV:", "Act V:", "Act VI:", "Act VII:"):
                self.assertIn(act, uns)

            tc, lake, obl = emit_lean_obligations(paths["lean4"], package_name="TestObl", artifacts=[ab, rl])
            self.assertTrue(tc.is_file() and lake.is_file() and obl.is_file())
            obl_text = obl.read_text(encoding="utf-8")
            for forbidden in ("sorry", "admit", "axiom "):
                # Only allow mention inside header comment? Strip block comment first.
                body_only = obl_text.split("-/", 1)[1]
                self.assertNotIn(forbidden, body_only)
            self.assertIn("ObligationStatus.unproved", obl_text)

    def test_cli_offline_with_opt_in_bundle_dir(self) -> None:
        import os
        import subprocess
        import sys
        with TemporaryDirectory() as tmp:
            plan_path = Path(tmp) / "plan.json"
            plan_path.write_text(
                json.dumps({
                    "schema": "nano.plan/v1",
                    "question": "CLI bundle smoke test",
                    "steps": [
                        {
                            "number": 1,
                            "basin": "Operad",
                            "assignment": "Emit one test record.",
                            "deliverable": "One typed JSON record.",
                            "blind": False,
                            "dependencies": [],
                        }
                    ],
                }),
                encoding="utf-8",
            )
            ledger = Path(tmp) / "nano.jsonl"
            bundle = Path(tmp) / "out_bundle"
            env = dict(os.environ)
            env["PYTHONPATH"] = "experiments/sg0"
            proc = subprocess.run(
                [
                    sys.executable, "-m", "omega_engine_nano.code.cli",
                    "offline", "--plan", str(plan_path),
                    "--ledger", str(ledger), "--steps", "1",
                    "--bundle-dir", str(bundle), "--bundle-prefix", "clitest",
                    "--lean-package", "CliTestObligations",
                ],
                capture_output=True, text=True, check=False, env=env,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
            self.assertTrue((bundle / "ddc.jsonl").is_file())
            self.assertTrue((bundle / "uts.jsonl").is_file())
            self.assertTrue((bundle / "uns.md").is_file())
            self.assertTrue((bundle / "lean4" / "lakefile.toml").is_file())
            self.assertTrue((bundle / "walk_catalog_summary.json").is_file())
            summary = json.loads((bundle / "walk_catalog_summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["prefix"], "clitest")
            self.assertEqual(summary["calls"], 1)


if __name__ == "__main__":
    unittest.main()

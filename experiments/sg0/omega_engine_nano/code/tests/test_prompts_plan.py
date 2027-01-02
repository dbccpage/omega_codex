"""Regression tests for declarative plan loading and context accounting (R03, R04)."""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from omega_engine_nano.code.prompts import (
    build_prompt_package,
    load_plan,
    load_plan_manifest,
    validate_steps,
    Step,
)
from omega_engine_nano.code.records import Basin

OPERAD_MANIFEST = Path(__file__).resolve().parents[3] / "walks" / "operads" / "plan.json"


def _write_manifest(folder: Path, data: dict) -> Path:
    path = folder / "plan.json"
    path.write_text(json.dumps(data), encoding="utf-8")
    return path


class PlanAndContextTests(unittest.TestCase):
    def test_operad_manifest_loads_25_steps_with_declared_blind_and_deps(self) -> None:
        steps, meta = load_plan_manifest(OPERAD_MANIFEST)
        self.assertEqual(meta["schema"], "nano.plan/v1")
        self.assertEqual(len(steps), 25)
        self.assertEqual([s.number for s in steps if s.blind], [4, 16, 24])
        self.assertEqual(steps[24].read_steps, tuple(range(1, 25)))
        self.assertEqual(meta["max_context_chars"], 40000)

    def test_blind_step_with_dependencies_injects_no_findings(self) -> None:
        steps, _ = load_plan_manifest(OPERAD_MANIFEST)
        step_24 = steps[23]
        self.assertTrue(step_24.blind)
        self.assertEqual(step_24.read_steps, (23, 18))
        findings = [
            {"step": 18, "status": "answered", "proposal": {"statement": "S18", "next_attack": "A18"}, "verification": {}},
            {"step": 23, "status": "answered", "proposal": {"statement": "S23", "next_attack": "A23"}, "verification": {}},
        ]
        pkg = build_prompt_package("Q?", step_24, findings, 40000)
        self.assertTrue(pkg.blind)
        self.assertEqual(pkg.required_steps, (23, 18))
        self.assertEqual(pkg.included_steps, ())
        payload = json.loads(pkg.prompt)
        self.assertEqual(payload["findings"], [])
        self.assertIsNone(payload["repetition_warning"])

    def test_rejects_duplicate_unknown_forward_and_invalid_basin(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            bad_cases = [
                # duplicate step number
                [{"number": 1, "basin": "Operad", "assignment": "a", "deliverable": "d"},
                 {"number": 1, "basin": "Antibody", "assignment": "b", "deliverable": "d"}],
                # unknown dependency
                [{"number": 1, "basin": "Operad", "assignment": "a", "deliverable": "d", "dependencies": [9]}],
                # forward dependency
                [{"number": 1, "basin": "Operad", "assignment": "a", "deliverable": "d", "dependencies": [2]},
                 {"number": 2, "basin": "Antibody", "assignment": "b", "deliverable": "d"}],
                # invalid basin
                [{"number": 1, "basin": "Nonexistent", "assignment": "a", "deliverable": "d"}],
                # self-cycle
                [{"number": 1, "basin": "Operad", "assignment": "a", "deliverable": "d", "dependencies": [1]}],
            ]
            for steps in bad_cases:
                path = _write_manifest(root, {"schema": "nano.plan/v1", "steps": steps})
                with self.assertRaises(ValueError):
                    load_plan_manifest(path)

    def test_legacy_markdown_plan_rejects_25_steps_without_manifest(self) -> None:
        md_plan = Path(__file__).resolve().parents[3] / "walks" / "operads" / "nano_walk_plan.md"
        with self.assertRaisesRegex(ValueError, "legacy Markdown plans"):
            load_plan(md_plan)

    def test_context_budget_distinguishes_optional_and_mandatory_deps(self) -> None:
        step = Step(4, Basin.OPERAD, "Task.", "Deliverable.", False, (1,))
        findings = [
            {"step": 1, "status": "answered", "proposal": {"statement": "M" * 400, "next_attack": ""}, "verification": {}},
            {"step": 2, "status": "answered", "proposal": {"statement": "O" * 400, "next_attack": ""}, "verification": {}},
            {"step": 3, "status": "answered", "proposal": {"statement": "P" * 400, "next_attack": ""}, "verification": {}},
        ]
        # Force optional trimming while keeping mandatory step 1.
        full = build_prompt_package("Q?", step, findings, 20000)
        tight_limit = len(full.prompt) - 300
        trimmed = build_prompt_package("Q?", step, findings, tight_limit)
        self.assertIn(1, trimmed.included_steps)
        self.assertTrue(trimmed.omitted_optional_steps)
        self.assertEqual(trimmed.omitted_required_steps, ())

        # Refuse when mandatory dep cannot fit under strict mode.
        with self.assertRaisesRegex(ValueError, "mandatory dependencies"):
            build_prompt_package("Q?", step, findings, 1200)

    def test_validate_steps_rejects_four_same_basin_in_a_row(self) -> None:
        steps = [Step(i, Basin.OPERAD, "a", "d") for i in range(1, 5)]
        with self.assertRaisesRegex(ValueError, "rotate basin"):
            validate_steps(steps)


if __name__ == "__main__":
    unittest.main()

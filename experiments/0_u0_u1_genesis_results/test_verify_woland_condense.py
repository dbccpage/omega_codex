"""Drive the shipped Woland condensation checker against the shipped runs."""

import json
import unittest
from pathlib import Path

import verify_woland_condense as gate


ROOT = Path(__file__).resolve().parent
ARTIFACT = ROOT / "woland_condensed_02_08.md"
FOLDERS = (
    "02_finite-completion",
    "03_glyph-growth",
    "04_read-and-update",
    "05_who-answered",
    "06_woland-receipt",
    "07_mub-leaf",
    "08_frozen-genesis",
)


class CondensedRunTests(unittest.TestCase):
    def test_shipped_artifact_accepts_seven_folders(self):
        accepted = gate.check_document(ARTIFACT.read_text(encoding="utf-8"))
        self.assertEqual(list(accepted), list(FOLDERS))

    def test_equal_demands_are_rejected(self):
        text = ARTIFACT.read_text(encoding="utf-8")
        broken = text.replace(
            '"demand": "budget_halt"',
            '"demand": "requirement_open"',
            1,
        )
        self.assertNotEqual(broken, text)
        with self.assertRaises(ValueError):
            gate.check_document(broken)

    def test_positive_curl_blocks_terminalize(self):
        step = {
            "seq": 2,
            "letter": "T",
            "outcome": "Executed",
            "actor": "woland_general_solver",
            "before_state": "S0",
            "after_state": "S0",
            "phi_1": "1/1",
            "gamma_2": "1/1",
            "witness": "open",
            "loss_ledger": None,
            "refusal_reason": None,
            "prev_step_hash": "abc",
            "authority_effect": "None",
        }
        opening = {
            "seq": 1,
            "letter": "C",
            "outcome": "Executed",
            "actor": "woland_general_solver",
            "before_state": "S0",
            "after_state": "S0",
            "phi_1": "1/1",
            "gamma_2": "1/1",
            "witness": "open",
            "loss_ledger": None,
            "refusal_reason": None,
            "prev_step_hash": None,
            "authority_effect": "None",
        }
        opening["step_hash"] = gate.sha256_json(
            {key: value for key, value in opening.items() if key != "step_hash"}
        )
        step["prev_step_hash"] = opening["step_hash"]
        step["step_hash"] = gate.sha256_json(
            {key: value for key, value in step.items() if key != "step_hash"}
        )
        with self.assertRaisesRegex(ValueError, "gamma_2"):
            gate.check_step_laws([opening, step])

    def test_source_folders_keep_their_prompts(self):
        for folder in FOLDERS:
            self.assertTrue((ROOT / folder / "prompt.md").is_file(), folder)
        missing = ("07_mub-leaf", "08_frozen-genesis")
        for folder in missing:
            self.assertFalse((ROOT / folder / "fugu.md").is_file(), folder)
            receipt = json.loads(
                (ROOT / folder / "receipts" / "fugu-01.json").read_text(encoding="utf-8")
            )
            self.assertEqual(receipt["state"], "limited")


if __name__ == "__main__":
    unittest.main()

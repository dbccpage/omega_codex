"""Independent controls for the PR 587 witness and replay boundaries."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve()
REPO_ROOT = _HERE.parents[6]
COMP_ROOT = REPO_ROOT / "atlas" / "archive" / "007_computation_and_information" / "000_from_u0_to_computation"
PKG_ROOT = COMP_ROOT / "docs" / "pfp_classical_computation"
CODE_ROOT = COMP_ROOT / "code"
if str(CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(CODE_ROOT))

from pfp_cc.canonical import canonical_json_bytes, sha256_bytes
from pfp_cc.oracles import evaluate_raw_reply, grade_task_reply
from pfp_cc.prompt_family import replay_run_directory

TASK = "WITNESSED_INTERNAL_TRANSITION_U0_V1"
FIXTURE = PKG_ROOT / "evidence/replay_fixtures/fx_wit_fugu_construction"


class TestReviewRegressions(unittest.TestCase):
    def test_disconnected_transition_is_refused(self) -> None:
        reply = json.loads((FIXTURE / "raw_output.txt").read_text(encoding="utf-8"))
        c = reply["construction"]
        c["claimed_level"] = "L2_GAUGE_INVARIANT_INTERNAL_CHANGE"
        c["configurations"] += ["extra_before", "extra_after"]
        c["symmetry_action"].update(extra_before="extra_before", extra_after="extra_after")
        c["transition"] = {x: x for x in c["configurations"]}
        c["transition"]["extra_before"] = "extra_after"
        c["readout"].update(extra_before="initial", extra_after="final")
        c["before_after_witness"] = {
            "before": "extra_before", "after": "extra_after",
            "readout_before": "initial", "readout_after": "final",
        }
        receipt = grade_task_reply(TASK, reply)
        self.assertFalse(receipt["accepted"])
        self.assertTrue(any("embedded U0" in e for e in receipt["errors"]))
        self.assertTrue(any("native_occurrence_orbit" in e for e in receipt["errors"]))
        self.assertEqual(receipt["transition_meta"]["verified_levels"], ["L1_SUPPLIED_FINITE_COMPUTATION"])

    def test_invalid_u0_swap_is_a_typed_refusal(self) -> None:
        reply = json.loads((FIXTURE / "raw_output.txt").read_text(encoding="utf-8"))
        c = reply["construction"]
        c["u0"]["swap"] = {x: x for x in c["u0"]["carrier"]}
        receipt = evaluate_raw_reply(TASK, json.dumps(reply))
        self.assertFalse(receipt["accepted"])
        self.assertEqual(receipt["terminal"], "TYPED_REFUSAL")
        self.assertTrue(any("fixed-point-free" in e for e in receipt["errors"]))

    def test_replay_recomputes_semantic_receipt_fields(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pr587-regression-") as tmp:
            dst = Path(tmp) / "fixture"
            shutil.copytree(FIXTURE, dst)
            rendered = json.loads((dst / "rendered_prompt.json").read_text(encoding="utf-8"))
            current = evaluate_raw_reply(
                TASK, (dst / "raw_output.txt").read_text(encoding="utf-8"),
                response_schema=rendered["response_schema"]["schema"],
                task_kind=rendered.get("task_kind"),
            )
            manifest = json.loads((dst / "replay_manifest.json").read_text(encoding="utf-8"))
            manifest["checker_digest"] = current["checker_sha256"]

            def save(receipt: dict) -> None:
                (dst / "host_receipt.json").write_bytes(canonical_json_bytes(receipt))
                manifest["receipt_digest"] = sha256_bytes(canonical_json_bytes(receipt))
                (dst / "replay_manifest.json").write_bytes(canonical_json_bytes(manifest))

            save(current)
            self.assertEqual(replay_run_directory(dst)["status"], "REPLAY_VERIFIED")
            mutations = {
                "terminal": "TYPED_RESIDUAL",
                "errors": ["forged error"],
                "transition_meta": {"verified_levels": ["L5_PROGRAMMABLE_COMPUTER"]},
            }
            for field, value in mutations.items():
                with self.subTest(field=field):
                    forged = copy.deepcopy(current)
                    forged[field] = value
                    save(forged)
                    result = replay_run_directory(dst)
                    self.assertEqual(result["status"], "RECEIPT_DIGEST_MISMATCH")
                    self.assertEqual(result["field"], field)

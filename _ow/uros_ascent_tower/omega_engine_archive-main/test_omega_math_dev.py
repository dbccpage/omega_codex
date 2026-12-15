from __future__ import annotations

import argparse
import datetime as dt
import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).parents[1] / "scripts" / "omega_math_dev.py"
SPEC = importlib.util.spec_from_file_location("omega_math_dev", SCRIPT)
assert SPEC and SPEC.loader
omega_math_dev = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = omega_math_dev
SPEC.loader.exec_module(omega_math_dev)


QUEUE = """# Queue
| id | kind | sources | status | tier | dependents | last_touched | note |
|---|---|---|---|---|---|---|---|
| ENC-0001 | theorem | source | DONE | T2 | 3 | 2026-07-10 | done |
| ENC-0002 | theorem | source | BLOCKED@develop: needs ENC-0001 | T2 | 2 | 2026-07-01 | blocked |
| ENC-0003 | theorem | source | BLOCKED@develop: open mathematics | T3 | 1 | 2026-07-01 | blocked |
| ext:example | extension | source | QUEUED | T1 | 4 | 2026-07-12 | queued |
"""

ROLLUP = """# Rollup
| id | name | status | lean_status | lean_refs | has §Lean Obligations |
|---|---|---|---|---|---|
| ENC-0001 | Ready | PROVED-PROSE | NOT-STARTED | — | yes |
| ENC-0002 | Partial | PROVED-PROSE | MECHANIZED-PARTIAL | X.lean | yes |
| ENC-0003 | Built | MECHANIZED | MECHANIZED | X.lean | yes |
"""


class OmegaMathDevTests(unittest.TestCase):
    def test_dashboard_counts_lifecycle_and_fast_track(self):
        queue, malformed = omega_math_dev.parse_queue_text(QUEUE)
        self.assertEqual([], malformed)
        rollup = omega_math_dev.parse_rollup_text(ROLLUP)
        with tempfile.TemporaryDirectory() as directory:
            packet = Path(directory) / "packet.md"
            packet.write_text("## 13\nCurrent: OpenResidual\n", encoding="utf-8")
            data = omega_math_dev.build_dashboard(
                queue, rollup, [packet], dt.date(2026, 7, 13)
            )
        self.assertEqual(4, data["total_queue_items"])
        self.assertEqual(2, data["blocked"])
        self.assertEqual({"develop": 2}, data["blocked_by_stage"])
        self.assertEqual(1, data["done_last_7_days"])
        self.assertEqual(1, data["lean_mechanized"])
        self.assertEqual(1, data["lean_fast_track_eligible"])
        self.assertEqual(["ext:example", "sync-required"], data["next_3"])

    def test_queue_note_may_contain_exact_norm_bars(self):
        text = (
            "| PL-012-1 | mechanical | ledger | DISCHARGED 2026-06-22: suite present "
            "| T1 | 0 | 2026-06-22 | accept iff exact ||d1 h||_1 |\n"
        )
        rows, malformed = omega_math_dev.parse_queue_text(text)
        self.assertEqual([], malformed)
        self.assertEqual(1, len(rows))
        self.assertEqual("accept iff exact ||d1 h||_1", rows[0].note)
        self.assertEqual("MALFORMED", omega_math_dev.status_kind(rows[0].status))

    def test_recovery_is_conservative_and_applies_discharged_dependency(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            queue_path = root / "queue.md"
            rollup_path = root / "rollup.md"
            queue_path.write_text(QUEUE, encoding="utf-8")
            rollup_path.write_text(ROLLUP, encoding="utf-8")
            original_guard = omega_math_dev.ensure_queue_clean
            omega_math_dev.ensure_queue_clean = lambda *_args: None
            try:
                results, count = omega_math_dev.recover_queue(
                    queue_path,
                    rollup_path,
                    root,
                    True,
                    dt.date(2026, 7, 13),
                )
            finally:
                omega_math_dev.ensure_queue_clean = original_guard
            by_id = {result.item_id: result for result in results}
            self.assertEqual(1, count)
            self.assertTrue(by_id["ENC-0002"].recoverable)
            self.assertFalse(by_id["ENC-0003"].recoverable)
            written = queue_path.read_text(encoding="utf-8")
            self.assertIn("| ENC-0002 | theorem | source | QUEUED |", written)
            self.assertIn("RECOVERED 2026-07-13", written)
            self.assertIn("BLOCKED@develop: open mathematics", written)

    def test_lean_candidates_require_prose_ready_and_not_started(self):
        rows = omega_math_dev.parse_rollup_text(ROLLUP)
        selected = [
            row
            for row in rows
            if row.lean_status == "NOT-STARTED"
            and row.status in omega_math_dev.READY_ENTRY_STATUSES
        ]
        self.assertEqual(["ENC-0001"], [row.item_id for row in selected])

    def test_lean_target_resolves_unique_gt_suffix(self):
        with tempfile.TemporaryDirectory() as directory:
            lakefile = Path(directory) / "lakefile.lean"
            lakefile.write_text(
                "lean_lib «Paper999_GTLA» where\nlean_lib «Paper041» where\n",
                encoding="utf-8",
            )
            self.assertEqual(
                "Paper999_GTLA", omega_math_dev.lean_target_for("999", lakefile)
            )
            self.assertEqual(
                "Paper041", omega_math_dev.lean_target_for("041", lakefile)
            )
            lakefile.write_text(
                "lean_lib «Paper999_GTLA» where\nlean_lib «Paper999_ALT» where\n",
                encoding="utf-8",
            )
            self.assertIsNone(omega_math_dev.lean_target_for("999", lakefile))

    def test_experiment_record_has_harness_shape_and_is_immutable(self):
        args = argparse.Namespace(
            recorded_at="2026-07-13T12:00:00+00:00",
            experiment_id="mathdev-20260713-enc-0001",
            item_id="ENC-0001",
            hypothesis="SKETCH to PROVED-PROSE",
            attempted_status="PROVED-PROSE",
            diff_hash="a" * 64,
            changed_path=["entry.md"],
            allowed_path=["entry.md"],
            base_commit="b" * 40,
            gate=["adversary:pass"],
            parent_experiment_id=None,
            loop_manifest_sha256=None,
            near_duplicate_of=None,
            wall_limit_seconds=60,
            model="test-model",
            run_id="run-1",
            seed=None,
            token_count=12,
            status="keep",
            reason_code="acceptance-rule-met",
            wall_seconds=2.5,
            rollback_performed=False,
            adversary_tier="T1",
            regen_exit_code=0,
            lean_target=None,
            lean_exit_code=None,
            axiom_audit=None,
            protected_manifest_before=None,
            protected_manifest_after=None,
        )
        original_git_output = omega_math_dev.git_output
        omega_math_dev.git_output = lambda *_args, **_kwargs: "tree"
        try:
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                experiments = root / "experiments"
                record = omega_math_dev.build_experiment_record(args, root, experiments)
                path = omega_math_dev.write_experiment_record(
                    record, experiments, False
                )
                loaded = json.loads(path.read_text(encoding="utf-8"))
                self.assertEqual(
                    omega_math_dev.SCHEMA_VERSION, loaded["schema_version"]
                )
                self.assertEqual("ENC-0001", loaded["omega_math_dev"]["item_id"])
                self.assertEqual("a" * 64, loaded["change"]["diff_sha256"])
                self.assertEqual(12, loaded["cost"]["model_tokens"])
                with self.assertRaises(FileExistsError):
                    omega_math_dev.write_experiment_record(record, experiments, False)
        finally:
            omega_math_dev.git_output = original_git_output


if __name__ == "__main__":
    unittest.main()

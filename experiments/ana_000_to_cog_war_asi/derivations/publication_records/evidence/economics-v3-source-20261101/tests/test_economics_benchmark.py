import copy
import itertools
import json
import unittest
import tempfile
from pathlib import Path

from witnessed_decisions.economics_benchmark import METHODS, run, trial, audit, replay
from witnessed_decisions.economics_validation import validate_records


class EconomicsBenchmarkTests(unittest.TestCase):
    def test_equal_acquisition_and_balanced_order(self):
        result = run(6, states=[0, 100, 101, 120])
        for a, rep in itertools.product([0, 100, 101, 120], range(6)):
            group = [
                r
                for r in result["rows"]
                if r["state_index"] == a and r["repetition"] == rep
            ]
            self.assertEqual(len({r["acquired_sha256"] for r in group}), 1)
            self.assertEqual(len({r["source_sha256"] for r in group}), 1)
            self.assertEqual([r["acquisition_reads"] for r in group], [2, 2, 2])
            self.assertTrue(all(r["correct"] for r in group))
        for a, method in itertools.product([0, 100, 101, 120], METHODS):
            positions = [
                r["position"]
                for r in result["rows"]
                if r["state_index"] == a and r["method"] == method
            ]
            self.assertEqual(sorted(positions), [0, 0, 1, 1, 2, 2])

    def test_representation_repair_and_byte_accounting(self):
        source = {"snapshot": "test", "total": 100, "b": -20}
        for method in METHODS:
            row, data = trial(source, method)
            artifact = json.loads(data)
            self.assertEqual(len(data), row["retained_jsonl_bytes"])
            self.assertEqual(row["verdict"], "refuted")
            self.assertEqual(row["authorization"], "denied")
            fields = [o["field"] for o in artifact["request"]["observations"]]
            full = method == "full_information"
            self.assertEqual(fields, ["total", "b" if full else "b_nonnegative"])
            self.assertEqual(row["repair_requests"], 0 if full else 1)
            self.assertEqual(
                row["costs"]["verification_common"]["calls"], 1 if full else 2
            )
            self.assertEqual(
                row["costs"]["verification_receipt"]["calls"],
                2 if method == METHODS[2] else 0,
            )

    def test_independent_audit_rejects_wrong_verdict_and_mandate(self):
        _, data = trial({"snapshot": "test", "total": 100, "b": 0}, METHODS[0])
        artifact = json.loads(data)
        request, output = artifact["request"], artifact["output"]
        self.assertTrue(audit(request, output))
        for key, value in (("verdict", "refuted"), ("authorization", "denied")):
            bad = copy.deepcopy(output)
            bad["result"][key] = value
            self.assertFalse(audit(request, bad))
        request["scope"]["units"] = "wrong"
        self.assertFalse(audit(request, output))

    def test_bounds(self):
        for repeats in (0, True, 61):
            with self.assertRaises(ValueError):
                run(repeats)
        for states in ([0, 0], [True], [], [121]):
            with self.assertRaises(ValueError):
                run(states=states)
        with self.assertRaises(ValueError):
            trial({"snapshot": "test", "total": 100, "b": True}, METHODS[0])

    def test_empty_or_unbound_run_cannot_pass_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            (p / "manifest.json").write_text('{"source_sha256":{},"output_sha256":{}}')
            (p / "rows.jsonl").write_text("")
            (p / "artifacts.jsonl").write_text("")
            with self.assertRaises(ValueError):
                replay(p)

    def test_semantic_replay_reconciles_accounts_design_and_transcript(self):
        lines = []
        summary = run(6, states=[0, 101], retain=lines.append)
        rows = summary.pop("rows")
        self.assertEqual(
            validate_records(summary, rows, lines)["replayed_artifacts"], 36
        )
        for key, value in (
            ("transmitted_json_bytes", 0),
            ("acquisition_reads", True),
            ("source_sha256", "forged"),
            ("position", 9),
            ("expected", "refuted"),
        ):
            bad = copy.deepcopy(rows)
            bad[0][key] = value
            with self.assertRaises(ValueError, msg=key):
                validate_records(summary, bad, lines)
        bad = copy.deepcopy(summary)
        bad["summary"][METHODS[0]]["retained_jsonl_bytes"] += 1
        with self.assertRaises(ValueError):
            validate_records(bad, rows, lines)
        with self.assertRaises(ValueError):
            validate_records(summary, rows[:-1], lines[:-1])
        bad = copy.deepcopy(rows)
        bad[0]["costs"]["acquisition"]["wall_ns"] = -1
        with self.assertRaises(ValueError):
            validate_records(summary, bad, lines)
        # Even a freshly rehashed artifact must satisfy the experiment contract.
        import hashlib
        from witnessed_decisions.economics_benchmark import encoded

        for field in ("messages", "request"):
            forged = json.loads(lines[0])
            if field == "messages":
                forged[field] = []
            else:
                forged[field]["scope"]["units"] = "wrong"
            newlines = list(lines)
            newlines[0] = encoded(forged) + b"\n"
            bad = copy.deepcopy(rows)
            bad[0]["artifact_sha256"] = hashlib.sha256(newlines[0]).hexdigest()
            with self.assertRaises(ValueError):
                validate_records(summary, bad, newlines)


if __name__ == "__main__":
    unittest.main()

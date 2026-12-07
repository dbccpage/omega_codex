"""Regression controls for the source-bound DAG, finite observer and submitted tape."""
import copy
from contextlib import redirect_stdout
from graphlib import CycleError
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_residue_separation as fields
import replay_residue_dag as replay


class ReplayTests(unittest.TestCase):
    def test_dependency_cycle_and_stale_source(self):
        dag = json.loads(replay.GRAPH.read_text())
        replay.validate_dag(dag, replay.ROOT)
        bad = copy.deepcopy(dag)
        bad["edges"].append({"from": "delayed", "to": "closure-only", "relation": "use_before"})
        with self.assertRaises(CycleError):
            replay.validate_dag(bad, replay.ROOT)
        dag["documents"][0]["git_blob_sha"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "source changed"):
            replay.validate_dag(dag, replay.ROOT)

    def test_open_goal_cannot_be_promoted(self):
        dag = json.loads(replay.GRAPH.read_text())
        next(n for n in dag["nodes"] if n["id"] == "distinct-primes")["status"] = "historical_repair"
        with self.assertRaisesRegex(ValueError, "unsupported closure"):
            replay.validate_dag(dag, replay.ROOT)

    def test_observer_uses_only_available_readouts(self):
        rows = {"x": dict(closure=0, at2=0, at3=0, demand=0),
                "y": dict(closure=0, at2=0, at3=1, demand=1)}
        self.assertEqual(replay.choose_observations(rows, list(rows), [], ["at2"]),
                         {"added": [], "unresolved": [["x", "y"]]})
        self.assertEqual(replay.choose_observations(rows, list(rows), [], ["at2", "at3"]),
                         {"added": ["at3"], "unresolved": []})
        rows["y"]["demand"] = 0
        self.assertEqual(replay.choose_observations(rows, list(rows), [], ["at2", "at3"]),
                         {"added": [], "unresolved": []})

    def test_exactly_two_signature_blocks(self):
        block = "LEMMA_SIG_BEGIN\nexample\nLEMMA_SIG_END\n"
        self.assertEqual(fields.extract_lemma_sig(2 * block), "example\n")
        for log in [block, 3 * block, block + block.replace("example", "changed")]:
            with self.subTest(log=log), self.assertRaises(SystemExit), redirect_stdout(io.StringIO()):
                fields.extract_lemma_sig(log)

    def test_correctly_rehashed_history_rejects_unauthorized_or_disconnected_rows(self):
        # The DDC digest omits authority_effect. Also try a rehashed break of state continuity.
        original = [json.loads(line) for line in fields.TRACE.read_text().splitlines()]
        block = "LEMMA_SIG_BEGIN\n" + fields.LEMMA.read_text() + "LEMMA_SIG_END\n"
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "signature.log"
            log.write_text(2 * block)
            target = Path(tmp) / "trace"
            for key, value, message in [("authority_effect", "CertifiedAuthority", "authority effect"),
                                        ("before_state", "unrelated", "disconnected")]:
                rows = copy.deepcopy(original)
                rows[3][key] = value
                prev = None
                for row in rows:
                    row["prev_step_hash"] = prev
                    prev = row["step_hash"] = fields.row_hash(row)
                target.write_text("".join(json.dumps(row) + "\n" for row in rows))
                stream = io.StringIO()
                with patch.object(fields, "TRACE", target), redirect_stdout(stream), self.assertRaises(SystemExit):
                    fields.check(fields.NOTE, log)
                self.assertIn(message, stream.getvalue())

    def test_gate_receipt_cannot_certify_extra_operations(self):
        receipt = json.loads((replay.HERE / "residue_square_receipt.json").read_text())["rust"]
        replay.verify_gate(receipt)
        receipt["per_defect"][0]["letters"] = "RΛ"
        with self.assertRaisesRegex(ValueError, "open binary projection"):
            replay.verify_gate(receipt)


if __name__ == "__main__":
    unittest.main()

"""Offline end-to-end checks. Run from the kit directory with python3 test_openrouter.py."""
import contextlib
import io
import json
import os
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from unittest.mock import patch

import review


class ReviewTest(unittest.TestCase):
    def test_serial_drafts_and_approved_memory(self):
        with tempfile.TemporaryDirectory() as work, patch.dict(os.environ, {}, clear=True):
            folder = Path(work)
            env = folder / ".env"
            env.write_text("OPENROUTER_API_KEY=fake-test-secret\nOPENROUTER_MODELS=a/one,b/two\n")
            args = Namespace(glm=True, sample=False, state=work, round="01", environment="",
                             model=None, env_file=env, card=None)
            calls = []

            def run(action):
                args.action = action
                with contextlib.redirect_stdout(io.StringIO()) as stdout:
                    review.run(args)
                return stdout.getvalue()

            def respond(req, timeout):
                self.assertEqual(req.get_header("Authorization"), "Bearer fake-test-secret")
                self.assertNotIn(b"fake-test-secret", req.data)
                body = json.loads(req.data)
                system, packet = [m["content"] for m in body["messages"]]
                self.assertIn("TRANSFER", system)
                self.assertIn("theorem opI_target", packet)
                self.assertNotIn("theorem opITarget", packet)
                calls.append(body["model"])
                card = json.loads(packet.split("matching this template\n")[1].split("Source follows")[0])
                card.update(role="example", supplied="opI", conclusion="target", limit="Nat",
                            test="try n=0", goals=["TRANSFER"], contribution=body["model"],
                            transfer=dict(law="LeftId", target="Target", law_status="refuted",
                                          target_status="supported", witness="opI"),
                            gaps=[dict(id="x", state="open", target="generalize", next_check="new family")])
                card["claims"] = [dict(name="opI_target", line=1, type_or_statement="Target opI",
                                       kind="example", assumptions="Nat", uses="flip_flip", axioms="unverified")]
                choice = dict(finish_reason="stop", message=dict(content=json.dumps(card)))
                return io.BytesIO(json.dumps(dict(choices=[choice])).encode())

            with patch("urllib.request.OpenerDirector.open", side_effect=respond):
                run("ask")
                run("ask")
            self.assertEqual(calls, ["a/one", "b/two"])
            self.assertEqual(json.loads(run("status"))["current_cards"], 0)
            comparison = run("compare")
            self.assertIn("a/one", comparison)
            self.assertIn("b/two", comparison)
            args.model = "b/two"
            run("record")
            self.assertIn("new family", run("next"))
            self.assertNotIn("a/one", run("next"))
            self.assertEqual(json.loads(run("map"))["TRANSFER"][0]["contribution"], "b/two")
            self.assertEqual(json.loads(run("status"))["next"], "AnomalonTrees.lean")
            with self.assertRaises(ValueError):
                run("record")


if __name__ == "__main__":
    unittest.main()

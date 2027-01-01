"""Stdlib-only test runner (PyYAML + repository dependencies, no pytest or Lean).

All transport replies are scripted. Finite/DDC receipts are actual host checks.
No network traffic, no credentials, and no machine proof is manufactured.
"""
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path

from omega_engine_nano.code.imported import nse, run, verify, woland

SEED = run.HERE / "research_logs" / "NSE0_SG008.yaml"


def reply(*extra, **s):
    """Rows written compactly, sent as moves. ``v`` rows are inlined into the moves that cite them."""
    def rows(kind):
        return [[p.strip() for p in r.split(" | ", 2 if kind == "v" else -1)] for r in re.split(rf"\n(?={kind}\d+ \|)", s.get(kind, "")) if r]
    checks = {i: {"kind": k, "payload": p if k == "lean" else json.loads(p)} for i, k, p in rows("v")}
    def cited(field):
        return [checks[c] for c in nse.ids_in(field)]
    moves = [{"op": "assume", "assumption": r[1], "scope": r[2]} for r in rows("a")]
    moves += [{"op": "prove", "claim": r[1], "proof": r[2], "checks": cited(r[3])} for r in rows("w")]
    moves += [{"op": "refute", "claim": r[1], "witness": r[2], "checks": cited(r[3])} for r in rows("o")]
    moves += [{"op": "operad", "signature": r[1], "scope": r[2], "prerequisites": r[3], "construction": r[4], "checks": cited(r[5])} for r in rows("op")]
    moves += [{"op": "antibody", "rejected": r[1], "scope": r[2], "trigger": r[3], "countermodel": r[4], "checks": cited(r[5])} for r in rows("ab")]
    moves += [{"op": "ddc", "letter": r[3], "source": r[1], "target": r[4], "checks": cited(r[6])} for r in rows("t")]
    moves += [{"op": "open", "obligation": r[1]} for r in rows("u")]
    return json.dumps({"moves": [*moves, *extra]})


def decision(ids, **changes):
    return json.dumps({
        "items": [{"id": i, "verdict": "accept", "check_faithful": True} for i in ids],
        "reject_all": False, "reason": "scripted fixture", "demand_preserved": True,
        "demand_note": "", "next_demand": "Give another finite obstruction with explicit terms.",
        **changes,
    })


class Scripted:
    def __init__(self, replies, cost=0.001):
        self.replies = iter(replies)
        self.calls = 0
        self.cost = cost

    def models(self):
        return {run.MODEL: {"slug": run.MODEL, "prompt": 3e-7, "completion": 1.2e-6}}

    def chat(self, body, timeout):
        self.calls += 1
        result = next(self.replies)
        if isinstance(result, BaseException):
            raise result
        return {"model": body["model"], "usage": {"cost": self.cost, "prompt_tokens": 100,
                "completion_tokens": 30}, "choices": [{"finish_reason": "stop", "message": {"content": result}}]}


def config(out, *args):
    return run.config(["--out", str(out), "--max-cost", "1", "--max-output-tokens", "512",
                       "--finite-only", "--no-reconstruction", *args])


def fixture(i):
    # Distinct finite countermodels as data, not model-generated executable code.
    examples = [
        ("irreflexive implies symmetric", {"n": 2, "rel": {"R": [[0, 1]]},
         "hold": ["all x. not R(x,x)"], "fail": ["all x y. (R(x,y) -> R(y,x))"]}),
        ("symmetric implies reflexive", {"n": 1, "rel": {"R": []},
         "hold": ["all x y. (R(x,y) -> R(y,x))"], "fail": ["all x. R(x,x)"]}),
        ("reflexive implies symmetric", {"n": 2, "rel": {"R": [[0, 0], [1, 1], [0, 1]]},
         "hold": ["all x. R(x,x)"], "fail": ["all x y. (R(x,y) -> R(y,x))"]}),
        ("transitive implies reflexive", {"n": 1, "rel": {"R": []},
         "hold": ["all x y z. (R(x,y) and R(y,z) -> R(x,z))"], "fail": ["all x. R(x,x)"]}),
        ("symmetric implies transitive", {"n": 2, "rel": {"R": [[0, 1], [1, 0]]},
         "hold": ["all x y. (R(x,y) -> R(y,x))"], "fail": ["all x y z. (R(x,y) and R(y,z) -> R(x,z))"]}),
    ]
    claim, payload = examples[i]
    return [reply(o=f"o1 | {claim} | Explicit finite structure in v1 | v1",
                     v="v1 | fin | " + json.dumps(payload)),
            decision(["o1"])]


class OfflineTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.out = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def test_finite_five_round_crash_resume_and_replay(self):
        self.assertEqual(verify.self_test(require_lean=False), [])
        first = Scripted(fixture(0) + fixture(1) + [KeyboardInterrupt()])
        with self.assertRaises(KeyboardInterrupt):
            run.play(config(self.out), first)
        rest = Scripted(sum((fixture(i) for i in range(2, 5)), []))
        report = run.play(config(self.out, "--resume"), rest)
        self.assertEqual(report["stop"], "HUMAN_REVIEW", report)
        self.assertEqual([g for g, _ in run.generations(self.out)], list(range(9, 14)))
        self.assertEqual(sum(m["rows"]["o"].get("admitted", 0) for m in report["rounds"]), 3)
        self.assertEqual(run.review(config(self.out, "--resume")), 0)
        blocked = Scripted([])
        self.assertEqual(run.play(config(self.out, "--resume"), blocked)["stop"], "HUMAN_REVIEW")
        self.assertEqual(blocked.calls, 0)

    def test_committed_live_record_replays(self):
        live = SEED.parent
        if not (live / "NSE0_SG009.yaml").is_file() or not (live / "ledger.jsonl").is_file():
            self.skipTest("historical live record not materialized")
        cfg = config(live, "--resume", "--review")
        path, packet = run.open_state(cfg)
        self.assertGreaterEqual(nse.generation(packet), 9)
        system = packet["system_prompt"]
        self.assertEqual(nse.acquired(system, 8), 3)
        self.assertEqual(run.review(cfg), 0)

    def test_demand_loss_cannot_commit_generation(self):
        text, _ = fixture(0)
        mock = Scripted([text, decision(["o1"], demand_preserved=False)])
        self.assertEqual(run.play(config(self.out), mock)["stop"], "DEMAND_FIDELITY_LOST")
        self.assertEqual(run.generations(self.out), [])

    def test_tamper_resume_stops_before_dispatch(self):
        report = run.play(config(self.out, "--single-round"), Scripted(fixture(0)))
        self.assertEqual(report["stop"], "ROUNDS_DONE", report)
        child = self.out / "NSE0_SG009.yaml"
        child.write_text(child.read_text(encoding="utf-8").replace("Explicit finite structure", "Edited finite structure"), encoding="utf-8")
        mock = Scripted([])
        self.assertEqual(run.play(config(self.out, "--resume"), mock)["stop"], "UNLICENSED_CHANGE")
        self.assertEqual(mock.calls, 0)

    def test_unreceipted_generation_is_not_adopted(self):
        report = run.play(config(self.out, "--single-round"), Scripted(fixture(0)))
        self.assertEqual(report["stop"], "ROUNDS_DONE")
        ledger = self.out / "ledger.jsonl"
        ledger.write_text("\n".join(line for line in ledger.read_text().splitlines() if json.loads(line)["event"] != "round") + "\n")
        self.assertEqual(run.play(config(self.out, "--resume"), Scripted([]))["stop"], "UNLICENSED_CHANGE")

    def test_invalid_bills_never_credit_the_ledger(self):
        mock = Scripted(fixture(0), cost=-1)
        report = run.play(config(self.out), mock)
        self.assertEqual(report["stop"], "BILL_INVALID", report)
        self.assertGreater(report["spent_usd"], 0)
        self.assertEqual(mock.calls, 1)

    def test_finite_pass_without_false_formula_cannot_admit_countermodel(self):
        text = reply(o="o1 | a claim | empty proof | v1", v='v1 | fin | {"n":1,"hold":["all x. x=x"]}')
        report = run.play(config(self.out, "--single-round"), Scripted([text, decision(["o1"])]))
        self.assertEqual(report["rounds"][0]["rows"]["o"], {"candidate": 1})

    def test_vacuity_is_not_refutation(self):
        r = verify.run_check("all", '{"n":2,"hyp":["ex x. x != x"],"goal":"all x. x=x"}')
        self.assertEqual(r["result"], "error")
        self.assertIn("vacuous", r["detail"])

    def test_no_false_punctuation_equivalence(self):
        self.assertNotEqual(woland._norm("x = y"), woland._norm("x != y"))
        self.assertNotEqual(woland._norm("P"), woland._norm("p"))

    def test_duplicate_check_is_not_duplicate_claim(self):
        first, _ = fixture(0)
        # Same receipt can support different written claims; equivalence is not a hash comparison.
        second = first.replace("irreflexive implies symmetric", "all irreflexive binary relations on two points are symmetric")
        a = run.play(config(self.out, "--single-round"), Scripted([first, decision(["o1"])]))
        b = run.play(config(self.out, "--single-round", "--resume"), Scripted([second, decision(["o1"])]))
        self.assertEqual(a["rounds"][0]["N"], 1)
        self.assertEqual(b["rounds"][0]["N"], 0)
        self.assertEqual(len(b["rounds"][0]["new_ids"]), 1)

    def test_operad_antibody_ddc_receipts(self):
        fin = '{"n":2,"rel":{"R":[[0,1]]},"hold":["all x. not R(x,x)"],"fail":["all x y. (R(x,y) -> R(y,x))"]}'
        bounded = '{"n":2,"rel":["R"],"hyp":["all x. not R(x,x)"],"goal":"all x y. (x = y -> not R(x,y))"}'
        cycle = '{"v":["a","b","c"],"e":[["a","b"],["b","c"],["c","a"]],"x":["1","1","-2"]}'
        text = reply(w="w1 | diagonal equality implies nonrelation under irreflexivity | bounded search | v2",
                        op="op1 | irreflexivity implies diagonal nonrelation | sizes 1..2 | irreflexive | substitute equals | v2 | F4 | admitted",
                        ab="ab1 | infer symmetry from irreflexivity | binary relations | irreflexive only | one edge | v1 | F4 | admitted",
                        t="t1 | cycle | q008 | E | zero | none | v3 | proposed",
                        v=f"v1 | fin | {fin}\nv2 | all | {bounded}\nv3 | ddc | {cycle}")
        report = run.play(config(self.out, "--single-round"), Scripted([text, decision(["w1","op1","ab1"])]))
        m = report["rounds"][0]
        self.assertEqual(m["rows"]["op"], {"candidate": 1})
        self.assertEqual(m["rows"]["w"], {"candidate": 1})
        self.assertEqual(m["rows"]["ab"], {"admitted": 1})
        self.assertEqual((m["N_admitted"],m["N_candidate"]), (1,2))
        self.assertEqual(m["repairs"]["ddc_exact_lawful"], 1)
        self.assertEqual(run.review(config(self.out)), 0)

    def test_comparison_rejects_missing_target_and_nonboolean_flags(self):
        item = {"id": "o008.1", "recovered": True, "equivalent": True,
                "extra_assumptions": "none", "proof_complete": True}
        report = {a: {"items": [item.copy()], "new_errors": [], "operads_reused": []}
                  for a in ("independent","assisted")}
        run._compare(json.dumps(report), {"o008.1"})
        with self.assertRaises(nse.NseError):
            run._compare(json.dumps(report), {"o008.1","o008.2"})
        report["assisted"]["items"][0]["recovered"] = "true"
        with self.assertRaises(nse.NseError):
            run._compare(json.dumps(report), {"o008.1"})

    def test_corrupt_ledger_stops_before_dispatch(self):
        (self.out / "ledger.jsonl").write_text('{"event":"reserve","call":1,"usd":-1}\n')
        mock = Scripted([])
        self.assertEqual(run.play(config(self.out), mock)["stop"], "LEDGER_INVALID")
        self.assertEqual(mock.calls, 0)

    def test_invalid_adjudicator_cross_reference(self):
        text, _ = fixture(0)
        d = json.loads(decision(["o1"]))
        d["items"][0]["duplicate_of"] = "op99999"
        with self.assertRaises(nse.NseError):
            woland.parse(json.dumps(d), nse.parse_moves(text, nse.load(SEED)["system_prompt"]), ["op001"])

    def test_finite_only_never_runs_lean(self):
        r = verify.run_check("lean", "theorem t : True := trivial", allow_lean=False)
        self.assertEqual(r["result"], "error")
        self.assertIn("disabled", r["detail"])

    def test_live_is_refused_before_provider_dispatch(self):
        r = run.play(config(self.out))
        self.assertEqual(r["stop"], "LIVE_TRANSPORT_UNAVAILABLE")

    def test_output_writer_lock(self):
        (self.out / ".sg0.lock").touch()
        self.assertEqual(run.play(config(self.out), Scripted([]))["stop"], "OUTPUT_LOCKED")


def demo(out):
    """Preserve all five generated YAML packets and actual replay receipts."""
    out.mkdir(parents=True, exist_ok=False)
    report = run.play(config(out), Scripted(sum((fixture(i) for i in range(5)), [])))
    print(json.dumps(report, indent=2))
    if report["stop"] != "HUMAN_REVIEW":
        return 1
    return run.review(config(out))


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--demo":
        raise SystemExit(demo(Path(sys.argv[2])))
    unittest.main()

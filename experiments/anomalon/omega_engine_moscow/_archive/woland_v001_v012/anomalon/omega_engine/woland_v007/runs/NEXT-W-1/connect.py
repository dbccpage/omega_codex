"""Check complete local Symbol Game replies and challenge their exclusive shape."""
import unittest
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
sys.path.insert(0, str(ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1"))
from replay import Case, compare, content_id, refused, run, success, wire

VERSION = "v007"


def replay_id(candidate):
    return content_id("woland-v007-replay", wire(candidate, sort=True))


def cases(_profile):
    def call(label, candidate, row):
        return Case(label, VERSION, "symbol", {"op":"dry_run", "candidate":candidate}, success(row))
    rejected = {"disposition":"refuse", "id":"local"}
    candidate = {"z": ["λ", {"huge":10**60}], "a":"x\ny"}
    other = {"disposition":{"value":"refuse"}}
    return [
        Case("older_command", "v006", "symbol", {}, refused("unknown command: symbol"), 1),
        call("typed_refusal", rejected, {"candidate":rejected, "refusal":"CANDIDATE_REFUSED", "replay_id":None}),
        call("local_replay", candidate, {"candidate":candidate, "refusal":None, "replay_id":replay_id(candidate)}),
        call("exact_disposition", other, {"candidate":other, "refusal":None, "replay_id":replay_id(other)}),
        Case("empty", VERSION, "symbol", {"op":"dry_run", "candidate":{}}, refused("EMPTY_CANDIDATE"), 1),
        Case("float", VERSION, "symbol", {"op":"dry_run","candidate":{"nested":[0.5]}}, refused("FLOAT_REFUSED"), 1),
        Case("missing_before_extra", VERSION, "symbol", {"op":"dry_run","odd":True}, refused("missing property: candidate"), 1),
    ]


def validate(case, payload):
    row = payload.get("row")
    if row is None:
        return []
    if not isinstance(row, dict) or not isinstance(row.get("candidate"), dict):
        return [case.label + ": malformed candidate row"]
    ref, rid = row.get("refusal"), row.get("replay_id")
    if (ref is None) == (rid is None):
        return [case.label + ": expected exactly one outcome"]
    if rid is not None and rid != replay_id(row["candidate"]):
        return [case.label + ": replay id differs from returned candidate"]
    return []


class ComparatorTest(unittest.TestCase):
    def test_rejects_both_null_and_both_set(self):
        case = cases("offline")[2]
        for refusal, rid in ((None, None), ("CANDIDATE_REFUSED", case.reply["row"]["replay_id"])):
            row = {"candidate":case.body["candidate"], "refusal":refusal, "replay_id":rid}
            observed = case.observation(0, success(row))
            self.assertTrue(compare(case, observed, validate))
            self.assertTrue(validate(case, observed["payload"]))


def self_cases():
    rows = cases("offline")
    return rows[2], rows[4], lambda reply: reply["row"].update(candidate={"z":"substituted"})


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(ComparatorTest)
        if not unittest.TextTestRunner().run(suite).wasSuccessful():
            sys.exit(1)
    run(__file__, VERSION, cases, validate, self_cases)

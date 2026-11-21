"""Recompute the two finite 19L57G1 searches from the pinned boundary_seed sources."""
import argparse
import json
from pathlib import Path
import sys


def replay(folder):
    sys.path.insert(0, str(folder / "code"))
    from boundary import challenge4, challenge5

    outcomes = {}
    for challenge, model in [(4, challenge4), (5, challenge5)]:
        receipt = json.loads((folder / "receipts" / f"challenge{challenge}.json").read_bytes())
        for reading in ("U", "O"):
            fresh = json.loads(json.dumps(model.reading_facts(reading)))
            assert fresh == receipt["readings"][reading]
            accepts = "satisfies" if challenge == 4 else "admits"
            candidates = [row for row in fresh["points"] if row[accepts] and row["one_step"]]
            outcome = {"points": len(fresh["points"])}
            for cost in ("mu1", "mu2"):
                price = min(row[cost] for row in candidates)
                winners = [row for row in candidates if row[cost] == price]
                classes = {json.dumps(row["class_key"]) for row in winners}
                assert price == fresh["minima_by_" + cost]["minimum"]
                assert {row["name"] for row in winners} == set(fresh["minima_by_" + cost]["points"])
                outcome[cost] = {"cost": price, "classes": len(classes), "winners": [row["name"] for row in winners]}
            if challenge == 5:
                outcome["domain"] = fresh["policy_separation"]
            outcomes[f"C{challenge}-{reading}"] = outcome
    return outcomes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary_seed", type=Path)
    actual = replay(parser.parse_args().boundary_seed.resolve())
    expected = json.loads(Path(__file__).with_name("boundary_replay.json").read_bytes())
    if actual != expected:
        raise SystemExit("Recomputed one-step minima or policy comparisons differ")
    print("Both readings of C4 and C5 match the pinned results")

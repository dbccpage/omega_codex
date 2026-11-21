"""Recompute the two finite 19L57G1 searches from the pinned boundary_seed sources."""
import argparse
import hashlib
import json
from pathlib import Path
import sys


# Git blob IDs at 19L57G1 revision 217130a61a1c591d42f746f7508ffa27b6f7b03b.
SOURCE_BLOBS = {
    "code/boundary/__init__.py": "246bed9f2586e43e579592c9461ecdbf239dc6fb",
    "code/boundary/challenge0.py": "bffce85958456497b29f763cf72143661385efcd",
    "code/boundary/challenge1.py": "0c2a0a2938e7a4a6a2cc5904a38d51ce18940c0e",
    "code/boundary/challenge2.py": "23733aa04c7f7f12edc0737d26d265e40372dcc7",
    "code/boundary/challenge3.py": "d6c0862ee1370b2b82fc81ad8b1b6161790a1ec0",
    "code/boundary/challenge4.py": "21e4e2e0b86ef72cf35863c6e9d9df1fdd10b28c",
    "code/boundary/challenge5.py": "c2b72f4023476040ebf8359fd294515820e5eb80",
    "code/boundary/model.py": "58133de48047b20390c30fffcb4bdf65949bd7d6",
    "code/boundary/presentation.py": "ba83ec9ccafd2ee2cd5d173f9f013c5746ed8733",
    "receipts/challenge4.json": "b6171ea6694c5b519ca36f178d1d19d741dfd62e",
    "receipts/challenge5.json": "dfbf81b5a6a257674de17b0b26a633a5b7726038",
}


def check_sources(folder):
    for name, expected in SOURCE_BLOBS.items():
        raw = (folder / name).read_bytes()
        header = f"blob {len(raw)}\0".encode("ascii")
        if hashlib.sha1(header + raw).hexdigest() != expected:
            raise ValueError(f"Source differs from the pinned Git blob: {name}")


def replay(folder):
    check_sources(folder)
    sys.path.insert(0, str(folder / "code"))
    from boundary import challenge4, challenge5

    outcomes = {}
    for challenge, model in [(4, challenge4), (5, challenge5)]:
        receipt = json.loads((folder / "receipts" / f"challenge{challenge}.json").read_bytes())
        for reading in ("U", "O"):
            fresh = json.loads(json.dumps(model.reading_facts(reading)))
            if fresh != receipt["readings"][reading]:
                raise ValueError(f"C{challenge}-{reading}: reading differs from the source receipt")
            accepts = "satisfies" if challenge == 4 else "admits"
            candidates = [row for row in fresh["points"] if row[accepts] and row["one_step"]]
            outcome = {"points": len(fresh["points"])}
            for cost in ("mu1", "mu2"):
                price = min(row[cost] for row in candidates)
                winners = [row for row in candidates if row[cost] == price]
                classes = {json.dumps(row["class_key"]) for row in winners}
                minimum = fresh["minima_by_" + cost]
                if price != minimum["minimum"] or {row["name"] for row in winners} != set(minimum["points"]):
                    raise ValueError(f"C{challenge}-{reading}: {cost} minimum or winners differ")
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

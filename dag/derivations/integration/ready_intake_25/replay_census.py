"""Replay the two finite canonical-key comparisons from a supplied 19L57G1 checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    root = parser.parse_args().checkout.resolve()
    evidence = json.loads(Path(__file__).with_name("iso_replay.json").read_bytes())
    for name, expected in evidence["input_sha256"].items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Source differs from pinned {evidence['revision']}: {name}")
    study = root / "research/iso_sound"
    sys.path[:0] = [str(study), str(root / "code")]
    from hunt import hunt
    from hunt_cl_iso import run_deep_hunt

    for name, run in [("hunt", hunt), ("hunt_deep", run_deep_hunt)]:
        observed = run()
        original = json.loads((study / "evidence" / f"{name}.json").read_bytes())
        if observed != original or observed != evidence["results"][name]:
            raise ValueError(f"Partition comparison changed: {name}")
        print(name, observed["regime_count"], observed["refined_class_count"],
              observed["falsifier_count"], flush=True)


if __name__ == "__main__":
    main()

"""Replay the November reading editions against their original receipt names."""

import argparse
import importlib.util
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
EDITIONS = ROOT / "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS"
RECORDED_ROOT = Path("atlas/archive/100_cognitive_warfare")


def main():
    spec = importlib.util.spec_from_file_location("reading_edition", EDITIONS / "verify_papers_009_010.py")
    archive = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(archive)
    archive.REPO = ROOT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=archive.PAPERS)
    parser.add_argument("--legacy-parent", type=Path)
    args = parser.parse_args()
    if args.paper == "009" and args.legacy_parent is None:
        parser.error("009 requires the pinned witnessed_decisions source via --legacy-parent")
    parent = args.legacy_parent.resolve() if args.legacy_parent else None
    actual = archive.verification(args.paper, parent)
    receipt = EDITIONS / archive.PAPERS[args.paper] / "receipts/reading_edition.json"
    expected = json.loads(receipt.read_bytes())
    for name in tuple(expected["input_sha256"]):
        path = Path(name)
        if path.is_relative_to(RECORDED_ROOT):
            current = (EDITIONS.relative_to(ROOT) / path.relative_to(RECORDED_ROOT)).as_posix()
            if current in expected["input_sha256"]:
                raise ValueError(f"Duplicate receipt input: {current}")
            expected["input_sha256"][current] = expected["input_sha256"].pop(name)
    if actual != expected:
        raise SystemExit(f"Replay differs from {receipt}")
    print(f"PASS Paper {args.paper}: all receipt fields and input hashes agree")


if __name__ == "__main__":
    main()

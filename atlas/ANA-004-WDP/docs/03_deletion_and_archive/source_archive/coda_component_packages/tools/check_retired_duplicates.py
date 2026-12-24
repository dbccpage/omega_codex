#!/usr/bin/env python3
"""Check the fixed WDP duplicate retirement against committed Git blobs."""
from __future__ import annotations

import argparse
import subprocess
from pathlib import Path

BASE = "a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831"
COSMOS = "atlas/papers/000_anomalon_cosmos"
ARCHIVE = COSMOS + "/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/coda_component_packages"
OWNERS = dict(zip(
    ("coda", "a", "q", "cs_q", "cs", "or", "mur", "fda", "foc", "coda_gtla"),
    ("ANA-100-CODA", "ANA-101-CODA-A", "ANA-102-CODA-Q", "ANA-103-CODA-CS-Q",
     "ANA-104-CODA-CS", "ANA-105-CODA-OR", "ANA-106-CODA-MUR", "ANA-107-CODA-FDA",
     "ANA-108-CODA-FOC", "ANA-109-CODA-GTLA"),
))
EXPECTED = {"coda": 70, "a": 27, "q": 40, "cs_q": 50, "cs": 32,
            "or": 46, "mur": 60, "fda": 44, "foc": 51, "coda_gtla": 58}
CONTROLS = {"MANIFEST.sha256", "SHA256SUMS"}


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args])


def blobs(ref: str, prefix: str) -> dict[str, tuple[str, str]]:
    result = {}
    for line in git("ls-tree", "-r", "-z", ref, "--", prefix + "/").split(b"\0"):
        if not line:
            continue
        meta, path = line.split(b"\t", 1)
        mode, kind, sha = meta.decode("ascii").split()
        if kind == "blob":
            result[path.decode("utf-8")[len(prefix) + 1:]] = (mode, sha)
    return result


def check(ref: str) -> int:
    errors = []
    total = 0
    for package, owner in OWNERS.items():
        before = blobs(BASE, f"{ARCHIVE}/{package}")
        after = blobs(ref, f"{ARCHIVE}/{package}")
        canonical = blobs(BASE, f"{COSMOS}/{owner}")
        removed = before.keys() - after.keys()
        total += len(removed)
        if len(removed) != EXPECTED[package]:
            errors.append(f"{package}: {len(removed)} deletions, expected {EXPECTED[package]}")
        for path in sorted(removed):
            candidates = [path]
            if path.endswith(".md.txt"):
                candidates.append(path[:-4])
            if not any(canonical.get(candidate) == before[path] for candidate in candidates):
                errors.append(f"{package}/{path}: no byte/mode-identical pinned owner")
        for name in CONTROLS & after.keys() & before.keys():
            if before[name] != after[name]:
                errors.append(f"{package}/{name}: historical control was altered")
    if total != 478:
        errors.append(f"total deletions {total}, expected 478")
    for error in errors:
        print("FAIL", error)
    if not errors:
        print(f"PASS: {total} retired paths match pinned owner blobs and retained controls")
    return int(bool(errors))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD", help="committed tree to audit")
    raise SystemExit(check(parser.parse_args().ref))

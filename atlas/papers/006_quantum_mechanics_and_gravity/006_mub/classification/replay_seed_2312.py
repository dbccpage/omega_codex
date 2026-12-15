"""Replay the deposited tree for seed 2312 and check an invalid leaf in a temporary copy."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "evidence" / "b2312"
SEED = 2312
CELL = [0, 0, 0, 0]
ROOT = [0, CELL]
LEAF = "leaves/1_0_0_0_0.json.gz"
EMPTY = "NORMAL FORM EMPTY"
CLASSIFIED = "NORMAL FORM CLASSIFIED"
FAILURE = "FAILED: sub-ball does not cover the entire closed cell"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_inputs(oracle):
    graph = json.loads((HERE / "2_dag.json").read_bytes())
    revision = graph["editions"]["CT"]["code_revision"]
    git = ["git", "-C", str(oracle)]
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    require(head == revision, f"Expected NoFourMUBS at {revision}, found {head}")
    package = "TripleClassification/certifier"
    changes = subprocess.check_output([*git, "status", "--porcelain", "--untracked-files=all", "--", package])
    require(not changes, "Use a clean checkout of the upstream certifier")
    packages = {}
    for line in (oracle / package / "requirements.txt").read_text().splitlines():
        name, pinned, expected = line.partition("==")
        if pinned:
            packages[name] = version(name)
            require(packages[name] == expected, f"Install {line} in the replay environment")

    index = (HERE / "evidence" / "balls.tsv").read_bytes()
    require(hashlib.sha256(index).hexdigest() == graph["evidence_sha256"]["balls.tsv"],
            "The deposited seed index has changed")
    row, = (r for r in csv.DictReader(io.StringIO(index.decode()), delimiter="\t") if r["ball"] == str(SEED))
    digest = hashlib.sha256()
    for name in ("tree.json", "leaves.tar"):
        digest.update(name.encode() + b"\0")
        digest.update((CERTIFICATE / name).read_bytes())
    require(digest.hexdigest() == row["certificate_sha256"], "Seed 2312 certificate digest mismatch")
    return revision, digest.hexdigest(), packages


def halve_leaf_radius(destination):
    """Copy the complete tree and all leaves, rebinding both hashes of the changed record."""
    (destination / "tree.json").write_bytes((CERTIFICATE / "tree.json").read_bytes())
    with (tarfile.open(CERTIFICATE / "leaves.tar") as original,
          tarfile.open(destination / "leaves.tar", "w") as altered):
        for member in original:
            stream = original.extractfile(member)
            if member.name == LEAF:
                leaf = json.loads(gzip.decompress(stream.read()))
                record = leaf["record"]
                old_radius = record["r"]
                record["r"] = (float.fromhex(old_radius) / 2).hex()
                record_hash = hashlib.sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()
                leaf["record_sha256"] = leaf["normal_form"]["record_sha256"] = record_hash
                payload = gzip.compress(json.dumps(leaf, separators=(",", ":")).encode(), mtime=0)
                member.size = len(payload)
                stream = io.BytesIO(payload)
            altered.addfile(member, stream)
    return {"leaf": LEAF, "original_radius": old_radius, "altered_radius": record["r"],
            "altered_record_sha256": record_hash}


def verify(oracle, certificate, workers, report_path, invalid=False):
    cmd = [sys.executable, "-I", "-B", str(oracle / "TripleClassification/certifier/certify.py"),
           "--root", str(oracle), "verify", str(certificate), "--ball", str(SEED),
           "--workers", str(workers), "--json", str(report_path)]
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
               VECLIB_MAXIMUM_THREADS="1")
    run = subprocess.run(cmd, env=env, stdout=sys.stderr)
    require(report_path.is_file(), f"Verifier exited {run.returncode} without a report")
    report = json.loads(report_path.read_bytes())
    expected = {"ball": SEED, "root": ROOT, "scope": "all", "nodes": 16,
                "verdict": "CLOSED", "counts": {CLASSIFIED: 8, EMPTY: 8}, "failed": []}
    if invalid:
        expected.update(verdict="OPEN", counts={CLASSIFIED: 8, EMPTY: 7, "FAILED": 1},
                        failed=[[1, CELL, FAILURE]])
    require(run.returncode == int(invalid), f"Unexpected verifier exit {run.returncode}")
    for field, value in expected.items():
        require(report[field] == value, f"Unexpected {field}: {report[field]!r}, expected {value!r}")
    return {field: report[field] for field in expected}, report["checker"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True, help="checkout of the pinned NoFourMUBS source")
    parser.add_argument("--workers", type=int, default=4, help="number of leaf workers (default 4)")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    oracle = args.oracle.resolve()
    revision, digest, packages = check_inputs(oracle)
    with tempfile.TemporaryDirectory(prefix="mub6-b2312-") as folder:
        work = Path(folder)
        positive, checker = verify(oracle, CERTIFICATE, args.workers, work / "original.json")
        mutation = halve_leaf_radius(work)
        negative, second_checker = verify(oracle, work, args.workers, work / "control.json", invalid=True)
        require(checker == second_checker, "The two runs used different verifiers")
    receipt = {"upstream_revision": revision, "certificate_sha256": digest, "checker": checker,
               "packages": packages, "original": positive, "mutation": mutation, "control": negative}
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

"""Verify this batch against the DAG, local sources and optional original inputs."""
import argparse
import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path
from urllib.parse import unquote

if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Run without -O or PYTHONOPTIMIZE.")

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TF_PREFIX = "https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(queue_file=None, tfqm=None):
    ledger = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
    dag = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
    nodes = {node["id"]: node for node in dag["nodes"]}
    report = (HERE / "README.md").read_text(encoding="utf-8")
    headings = re.findall(r"^## (OWE-\d+) · ", report, re.MULTILINE)
    sections = dict(zip(headings, re.split(r"^## OWE-\d+ · ", report, flags=re.MULTILINE)[1:]))
    rows = ledger["results"] + ledger["passed_over"]
    assert len(ledger["results"]) == 100 and len(ledger["passed_over"]) == 17
    assert len(headings) == len(set(headings)) == ledger["attempted"] == len(rows)
    assert set(headings) == {row["target"] for row in rows}
    reported_skips = re.findall(r"^## (OWE-\d+) · Passed over · ", report, re.MULTILINE)
    assert reported_skips == [row["target"] for row in ledger["passed_over"]]
    assert headings[-1] == ledger["last_attempted"]
    if queue_file:
        assert digest(queue_file) == ledger["queue_attachment_sha256"]
        section = queue_file.read_text(encoding="utf-8").split("Ready now (2153)", 1)[1].split("Second wave", 1)[0]
        queue = re.findall(r"^(OWE-\d+)$", section, re.MULTILINE)
        start = queue.index(ledger["previous_target"]) + 1
        assert queue[start:start + len(rows)] == headings
        assert queue[start + len(rows)] == ledger["next_target"]

    receipt_paths = json.loads((ROOT / "dag/derivations/lean_receipt_relocations.json").read_bytes())
    hashes = ledger["source_sha256"]
    for path, expected in hashes.items():
        if path.startswith(TF_PREFIX):
            if tfqm is None:
                continue
            _, relative = path[len(TF_PREFIX):].split("/", 1)
            source = tfqm / unquote(relative)
        else:
            source = ROOT / receipt_paths.get(path, path)
        assert digest(source) == expected, source

    inputs = defaultdict(set)
    discharges = defaultdict(set)
    for edge in dag["edges"]:
        if edge["kind"] == "motivates_bridge":
            inputs[edge["to"]].add(edge["from"])
        elif edge["kind"] == "extends_to" and nodes[edge["from"]]["bucket"] == "DERIVED":
            discharges[edge["to"]].add(edge["from"])

    docs = (HERE / "README.md").relative_to(ROOT).as_posix()
    for row in rows:
        node = nodes[row["target"]]
        assert sorted(row["queue_inputs"]) == sorted(inputs[row["target"]]), row["target"]
        statement = row["derivation"] if "derivation" in row else row["reason"]
        assert statement == sections[node["id"]].split("\n\n", 2)[1], node["id"]
        assert docs in node["artifacts"]["doc_refs"]
        for source in row["sources"]:
            assert source in hashes or source == "dag/derivation_dag.json", source
        if "owner" in row:
            owner = row["owner"]
            assert nodes[owner]["status_detail"] == "LEAN4_VERIFIED"
            assert node["status_detail"] == "DISCHARGED_PROOF_OBLIGATION"
            assert owner in discharges[node["id"]]
        elif node["status_detail"] != "OPEN_PROOF_OBLIGATION":
            # A later batch may close a target that the historical ledger left open.
            assert node["status_detail"] == "DISCHARGED_PROOF_OBLIGATION", node["id"]
            assert discharges[node["id"]], node["id"]
    assert sum("owner" in row for row in rows) == 4
    for path in re.findall(r"\]\(([^)]+)\)", report):
        if not path.startswith("https://"):
            assert (HERE / path).is_file(), path
    print("Verified 117 linked targets, 100 results, 17 passes and four native owners.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queue", type=Path, help="original open_derivation_targets.txt")
    parser.add_argument("--tfqm", type=Path, help="original TFQM tree at the revision in checks.md")
    args = parser.parse_args()
    verify(args.queue, args.tfqm)

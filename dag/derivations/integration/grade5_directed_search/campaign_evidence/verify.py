"""Check the published research records and the local source material they bind."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    graph_file = HERE.parent / "jobs.json"
    jobs = {job["id"]: job for job in json.loads(graph_file.read_text())["jobs"]}
    graph_hash = sha(graph_file)
    index = json.loads((HERE / "index.json").read_text())
    expected = {key for key in jobs if not key.startswith("PFP-")}
    found = [item["job"] for item in index]
    if len(found) != len(set(found)) or set(found) != expected:
        raise ValueError("expected exactly one research record for each mathematical task")

    dag = json.loads((ROOT / "dag/derivation_dag.json").read_text())
    nodes = {node["id"]: node for node in dag["nodes"]}
    for item in index:
        task = item["job"]
        receipt = item["receipt"]
        parent = "OWE-" + task.split("-")[0]
        if not nodes[parent]["statement"] or nodes[parent]["bucket"] != "OWED":
            raise ValueError(f"{parent} is missing its historical statement")
        node = nodes[parent]
        claim = {"statement": node["statement"], "holds_on": node.get("holds_on", []),
                 "incoming": [edge for edge in dag["edges"] if edge["to"] == parent]}
        encoded = json.dumps(claim, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()
        if hashlib.sha256(encoded).hexdigest() != item["dag_claim_sha256"]:
            raise ValueError(f"source claim or its incoming terms changed for {parent}")
        if receipt["job"] != task or receipt["graph_sha256"] != graph_hash:
            raise ValueError(f"wrong job or graph in {task}")
        artifact = (HERE / item["artifact"]).resolve(strict=True)
        artifact.relative_to(ROOT)
        if sha(artifact) != receipt["artifact_sha256"] or receipt["exit_code"] != 0:
            raise ValueError(f"artifact binding failed for {task}")
        sources = item["support"]
        for name, expected_hash in sources.items():
            bound = (ROOT / name).resolve(strict=True)
            bound.relative_to(ROOT)
            if sha(bound) != expected_hash:
                raise ValueError(f"support changed for {task}: {name}")
        reports = [p for p in sources if p.endswith("/campaign.md")]
        if len(reports) != 1 or f"| {task} " not in (ROOT / reports[0]).read_text():
            raise ValueError(f"missing task discussion for {task}")
        if not set(receipt.get("conditional_for", ())) <= {
            key for key in jobs if task in jobs[key]["requires"]
        }:
            raise ValueError(f"invalid conditional successor for {task}")
    print(f"Verified {len(index)} scoped task records, their report rows, artifact and support hashes, and all five historical OWE statements.")


if __name__ == "__main__":
    main()

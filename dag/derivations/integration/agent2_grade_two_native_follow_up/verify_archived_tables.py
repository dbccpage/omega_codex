"""Bind the Lean inputs to the pinned second-stream and growth exports."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess


REVISION = "217130a61a1c591d42f746f7508ffa27b6f7b03b"
SHA256 = {
    "second_stream": "b3dc56c463feaae5c2306dd87b2747faa828c5ce6a1e0537e966898e44a57e7c",
    "two_sided_commitment": "e49bbedb3f1d4f0b474c5c11da8129f63d5ecaa227fa23e69c6fd14e420538e1",
}
ROOT = Path(__file__).resolve().parents[4]
LEAN = ROOT / "fm/lean/ProofChecks/Reasoning/GradeTwo/Agent2ArchivedTables.lean"


def require(holds, reason):
    if not holds:
        raise ValueError(reason)


def archived(repo, series):
    path = f"research/{series}/receipts/full/{series}_full.json.gz"
    blob = subprocess.check_output(["git", "-C", str(repo), "show", f"{REVISION}:{path}"])
    raw = gzip.decompress(blob)
    require(hashlib.sha256(raw).hexdigest() == SHA256[series], f"changed {series} export")
    return json.loads(raw)


def availability_rows(export):
    projected = []
    witness = None
    runs = export["runs"]
    require(len(runs) == len({run["id"] for run in runs}) == 20, "wrong stream roster")
    for run in runs:
        retained = {}
        for edge in run["edges"]:
            info = edge["info"]
            if "item_count" not in info:
                continue
            key = edge["parent"], info["kind"], tuple(info["target"])
            cost = len(edge["response"])
            require(cost == info["item_count"], "retained edge does not match its item count")
            retained[key] = min(retained.get(key, cost), cost)
        for row in run["census_two_all_rows"]:
            key = row["node"], row["kind"], tuple(row["target"])
            if not (row["exists"] and key in retained and row["least_cost"] > retained[key]):
                continue
            require(row["kind"] in {"same", "apart"}, "unknown demand kind")
            triple = row["kind"] == "same", row["least_cost"], retained[key]
            projected.append(triple)
            if run["id"] == "L/parity/mu1" and key == (7, "same", (0, 2)):
                require(witness is None, "duplicate named witness")
                witness = row["valid"], triple
    require(witness == (1, (True, 2, 1)), "wrong same-demand witness")
    return projected


def growth_rows(export):
    projected = []
    trees = [tree for tree in export["trees"] if tree["commitment"] == "total_apart"]
    expected = {f"{reading}/total_apart/{measure}" for reading in ("L", "F") for measure in ("mu1", "mu2")}
    require(len(trees) == len(expected) and {tree["id"] for tree in trees} == expected, "wrong growth roster")
    for tree in trees:
        nodes = {node["id"]: node for node in tree["nodes"]}
        require(len(nodes) == len(tree["nodes"]), "duplicate node ID")
        for edge in tree["edges"]:
            if edge["challenge"] != "grow":
                continue
            parent = nodes[edge["parent"]]
            child = nodes[edge["child"]]
            data_before = len(parent["regime"]["data"])
            child_count = len(child["demands"])
            require(data_before == edge["info"]["data_before"], "growth edge does not match its input")
            require(child_count == edge["info"]["demands_after_growth"], "growth edge does not match its output")
            projected.append((len(parent["demands"]), child_count, data_before, len(parent["regime"]["insts"])))
    return projected


def declaration(name, lean_type, rows):
    def literal(value):
        return str(value).lower() if isinstance(value, bool) else str(value)

    items = ["(" + ", ".join(map(literal, row)) + ")" for row in rows]
    lines = ["  " + ", ".join(items[i:i + 8]) for i in range(0, len(items), 8)]
    return f"def {name} : List ({lean_type}) := [\n" + ",\n".join(lines) + "\n]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="19L57G1 repository containing the pinned commit")
    parser.add_argument("--emit", action="store_true", help="print the two native input declarations")
    args = parser.parse_args()
    availability = availability_rows(archived(args.checkout, "second_stream"))
    growth = growth_rows(archived(args.checkout, "two_sided_commitment"))
    records = (
        declaration("availability", "Bool × Nat × Nat", availability),
        declaration("growth", "Nat × Nat × Nat × Nat", growth),
    )
    if args.emit:
        print("\n\n".join(records))
        return
    text = LEAN.read_text(encoding="utf-8")
    require(all(text.count(record) == 1 for record in records), "archived inputs disagree with Lean")
    print(f"Verified {len(availability)} priced-out availability rows and {len(growth)} total-apart growth edges.")


if __name__ == "__main__":
    main()

"""Recount three finite worksheet results directly from their pinned Git blobs."""

import argparse
from collections import Counter
import gzip
import json
import math
from pathlib import Path
import subprocess

GENESIS = "217130a61a1c591d42f746f7508ffa27b6f7b03b"
PFP = "8050c66900899771766f33e8f5fdd200b7dd9120"


def blob(repo, revision, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", f"{revision}:{path}"])


def check(condition, message):
    if not condition:
        raise ValueError(message)


def detector(pfp):
    path = "pfp/documentation/detector_adequacy/results/stage_a_2026-10-15/stage_a_rows.jsonl"
    rows = [json.loads(line) for line in blob(pfp, PFP, path).splitlines()]
    mutants = [row for row in rows if row["role"] != "clean"]
    green = Counter(row["family"] for row in mutants if row["D1_E0b_citation_graph"]["status"] == "green")
    check(green == {"M3_deleted_citation": 300, "H1_drifted_given_copy": 300, "H6_length_mismatch": 300},
          f"unexpected false-green family counts {green}")
    n, k = len(mutants), sum(green.values())
    check((n, k) == (3000, 900), f"unexpected sample {k}/{n}")
    # P_p(X <= k) decreases with p. Its .05 crossing is the one-sided CP95 upper endpoint.
    log_coefficients = [math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1)
                        for i in range(k + 1)]
    lower, upper = k / n, 1.0
    for _ in range(54):
        p = (lower + upper) / 2
        cdf = math.fsum(math.exp(c + i * math.log(p) + (n - i) * math.log1p(-p))
                        for i, c in enumerate(log_coefficients))
        if cdf > 0.05:
            lower = p
        else:
            upper = p
    expected = 0.314069180
    check(expected - 0.5e-9 < lower <= upper < expected + 0.5e-9,
          f"unexpected CP endpoint bracket [{lower}, {upper}]")
    print(f"OWE-3666 {k}/{n}, {dict(green)}, one-sided CP95 {upper:.9f}")


def full_export(genesis, series):
    path = f"research/{series}/receipts/full/{series}_full.json.gz"
    return json.loads(gzip.decompress(blob(genesis, GENESIS, path)))


def availability(genesis):
    counts = Counter()
    witness = None
    for run in full_export(genesis, "second_stream")["runs"]:
        minima = {}
        for edge in run["edges"]:
            info = edge["info"]
            if "item_count" in info:
                key = (edge["parent"], info["kind"], tuple(info["target"]))
                cost = info["item_count"]
                minima[key] = min(minima.get(key, cost), cost)
        for row in run["census_two_all_rows"]:
            key = (row["node"], row["kind"], tuple(row["target"]))
            if row["exists"] and key in minima and row["least_cost"] > minima[key]:
                counts[row["kind"]] += 1
                if run["id"] == "L/parity/mu1" and key == (7, "same", (0, 2)):
                    witness = (row["valid"], row["least_cost"], minima[key])
    check(counts == {"apart": 161, "same": 58} and witness == (1, 2, 1),
          f"unexpected price comparison {counts}, {witness}")
    print(f"OWE-3672 {counts['same']} same of {counts.total()} priced-out rows; "
          "L/parity/mu1 node 7, pair (0,2): one valid offer costing 2, retained cost 1")


def growth(genesis):
    demands = Counter()
    runs = []
    for tree in full_export(genesis, "two_sided_commitment")["trees"]:
        if tree["commitment"] != "total_apart":
            continue
        runs.append(tree["id"])
        nodes = {node["id"]: node for node in tree["nodes"]}
        for edge in tree["edges"]:
            if edge["challenge"] == "grow":
                parent, child = nodes[edge["parent"]], nodes[edge["child"]]
                check(not parent["demands"], f"occupied growth parent in {tree['id']}")
                count = len(child["demands"])
                check(count == edge["info"]["demands_after_growth"], "growth edge disagrees with child")
                demands[count] += 1
    expected_runs = {f"{reading}/total_apart/{measure}" for reading in ["L", "F"] for measure in ["mu1", "mu2"]}
    check(len(runs) == 4 and set(runs) == expected_runs, f"unexpected growth trees {runs}")
    check(demands == {0: 22, 1: 134}, f"unexpected growth counts {demands}")
    print(f"OWE-3706 total_apart growth edges grouped by resulting demand count {dict(demands)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--genesis", required=True, type=Path, help="19L57G1 Git repository")
    parser.add_argument("--pfp", required=True, type=Path, help="proposal_fidelity_protocol_pfp Git repository")
    args = parser.parse_args()
    detector(args.pfp)
    availability(args.genesis)
    growth(args.genesis)

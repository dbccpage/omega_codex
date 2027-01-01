"""Read-only counts for 001_dag_audit.md. Run from the repository root: python3 -I dag/documentation/001_dag_audit.py"""

import collections
import glob
import graphlib
import json
import os
import re

Counter = collections.Counter


def load(pattern):
    return [json.load(open(path, encoding="utf-8")) for path in glob.glob(pattern, recursive=True)]


nodes = load("dag/v2/nodes/**/*.json")
edges = load("dag/v2/edges/**/*.json")
by_id = {n["id"]: n for n in nodes}
by_edge = {e["edge_id"]: e for e in edges}
print("nodes", len(nodes), "edges", len(edges))
print("duplicate ids", len(nodes) - len(by_id), len(edges) - len(by_edge))
print("buckets", dict(Counter(n["bucket"] for n in nodes)))
print("edge kinds", dict(Counter(e["kind"] for e in edges)))
print("edge gate_status", dict(Counter(e["gate_status"] for e in edges)))
print("node gate_status", dict(Counter(n["gate_status"] for n in nodes)))
print("edges with terms docs", sum(bool(e["edge_terms_docs"]) for e in edges))
print("dangling", sum(e["from_id"] not in by_id or e["to_id"] not in by_id for e in edges))
print("asymmetric", sum(
    i not in by_id.get(e["from_id"], {}).get("outgoing_edge_ids", [])
    or i not in by_id.get(e["to_id"], {}).get("incoming_edge_ids", [])
    for i, e in by_edge.items()))
print("empty holds_on", sum(not n["holds_on"] for n in nodes))

parents = {i: set() for i in by_id}
everything = {i: set() for i in by_id}
for e in edges:
    everything[e["to_id"]].add(e["from_id"])
    if e["is_deductive"]:
        parents[e["to_id"]].add(e["from_id"])
for name, graph in (("all edges", everything), ("deductive edges", parents)):
    order = list(graphlib.TopologicalSorter(graph).static_order())  # raises CycleError on a cycle
    print("acyclic:", name)
depth = {}
for v in order:
    depth[v] = 1 + max((depth[p] for p in parents[v]), default=-1)
print("max deductive depth", max(depth.values()))
below = set()
for v in order:
    if any(p in below or by_id[p]["status_detail"] == "OPEN_PROOF_OBLIGATION" for p in parents[v]):
        below.add(v)
print("DERIVED below an open obligation", sum(by_id[i]["bucket"] == "DERIVED" for i in below))

v1 = json.load(open("dag/derivation_dag.json", encoding="utf-8"))
print("v1/v2 id difference", len({n["id"] for n in v1["nodes"]} ^ set(by_id)), "v1 edges", len(v1["edges"]))

for kind in ("lean_decl", "rust_check", "local_disk"):
    paths = {a.get("file") or a.get("path") for n in nodes for a in n["artifacts"] if a["kind"] == kind}
    paths.discard(None)
    print(kind, "paths", len(paths), "not in tree", sum(not os.path.exists(p) for p in paths))

papers = glob.glob("atlas/**/paper.md", recursive=True)
found = [set(re.findall(r"\b(?:DER|OWE|TFQ)-\d+", open(p, encoding="utf-8").read())) for p in papers]
print("papers", len(papers), "citing a node id", sum(map(bool, found)), "distinct ids cited", len(set().union(*found)))

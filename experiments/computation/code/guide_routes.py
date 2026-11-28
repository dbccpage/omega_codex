"""Look up typed historical links for the Lean computation sources on a local DAG node."""
import argparse
import hashlib
import json
import sys
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from pathlib import Path

from check_lean_package import ROOT, require
from restore_snapshot import materialize

NOTE = "derivations/guide_routes.md"
PREFIX = "lean4/Computation/"
KINDS = {"supplies_terms", "derives", "extends_to", "motivates_bridge"}


def unique_object(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "repeated key in guide JSON")
    return result


def read_guide(graph, rows):
    ref = graph["guide"]
    row = next(r for r in rows if r["path"] == ref["path"])
    materialize(graph, [row])
    raw = Path(row["location"]).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == ref["sha256"] == row["sha256"], ref["path"])
    return json.loads(raw, object_pairs_hook=unique_object)


def indexed(records, label):
    result = {r["id"]: r for r in records}
    require(len(result) == len(records), "duplicate ID in " + label)
    return result


def audit(graph, rows, guide):
    nodes = indexed(guide["nodes"], "guide nodes")
    edges = [(e["from"], e["kind"], e["to"]) for e in guide["edges"]]
    edge_set = set(edges)
    require(len(edge_set) == len(edges), "duplicate typed guide edge")
    terms = guide["terms_catalog"]
    require(set(terms.values()) <= nodes.keys(), "missing term provider")
    order = TopologicalSorter()
    for key, n in nodes.items():
        order.add(key)
        for term in n["holds_on"]:
            owner = terms[term]
            require(owner == key or (owner, "supplies_terms", key) in edge_set, (key, term))
    for left, kind, right in edges:
        require(left in nodes and right in nodes and kind in KINDS, (left, kind, right))
        order.add(right, left)
    require(len(tuple(order.static_order())) == len(nodes), "guide order")
    buckets = Counter(n["bucket"] for n in nodes.values())
    require(dict(buckets) == {k: v["count"] for k, v in guide["buckets"].items()}, "guide buckets")

    embedded = {}
    for name, source in guide["source_graphs"].items():
        sub = source["graph"]
        subnodes = indexed(sub["nodes"], name + " nodes")
        routes = indexed(sub["routes"], name + " routes")
        records = indexed(sub["records"], name + " records")
        for n in subnodes.values():
            require(n["status"] in sub["status_legend"] and n["stage"] in sub["stages"], n["id"])
        for r in routes.values():
            require(set(r["inputs"]) <= subnodes.keys() and r["output"] in subnodes, r["id"])
        for r in records.values():
            require(r["parent_id"] is None or r["parent_id"] in records, r["id"])
        anchors = {k for r in records.values() for k in r["existing_derivation_dag_ids"]}
        embedded[name] = {"source_revision": source["revision"], "source_commit_in_graph": sub["source_commit"],
                          "nodes": len(subnodes), "routes": len(routes), "records": len(records),
                          "historical_anchors_without_embedded_node_or_route": sorted(anchors - subnodes.keys() - routes.keys())}

    core = {r["path"]: r for r in rows if r["path"].startswith(PREFIX) and r["path"].endswith(".lean")}
    primary = [n["artifacts"]["lean_file"] for n in nodes.values() if n["artifacts"].get("lean_file") in core]
    linked = {k for n in graph["nodes"] for k in n["source_refs"]}
    return {"authority_effect": "None", "nodes": len(nodes), "edges": len(edges), "edge_kinds": dict(Counter(e[1] for e in edges)),
            "terms": len(terms), "buckets": dict(buckets), "lean_inventory_entries": len(guide["lean_inventory"]),
            "review_checkpoints": len(guide["review_checkpoints"]), "embedded": embedded,
            "local_computation_sources": len(core), "matching_primary_cards": len(primary),
            "files_without_primary_card": sorted(core.keys() - set(primary)),
            "files_without_local_route": sorted(f for f, r in core.items() if r["id"] not in linked)}


def lookup(graph, rows, guide, key):
    local = indexed(graph["nodes"], "local nodes")
    require(key in local, "unknown local computation node " + key)
    refs = set(local[key]["source_refs"])
    nodes = indexed(guide["nodes"], "guide nodes")
    cards = defaultdict(list)
    links = defaultdict(list)
    for n in nodes.values():
        cards[n["artifacts"].get("lean_file")].append(n)
    for e in guide["edges"]:
        for end, other, direction in (("from", "to", "out"), ("to", "from", "in")):
            links[e[end]].append({"direction": direction, "kind": e["kind"], "id": e[other],
                                  "title": nodes[e[other]]["title"], "note": e["note"]})
    files = []
    for row in rows:
        if row["id"] not in refs or not row["path"].startswith(PREFIX) or not row["path"].endswith(".lean"):
            continue
        claims = [{"id": n["id"], "title": n["title"], "historical_bucket": n["bucket"],
                   "holds_on": {t: guide["terms_catalog"][t] for t in n["holds_on"]},
                   "links": links[n["id"]]} for n in cards[row["path"]]]
        files.append({"path": row["path"], "source_id": row["id"], "review_status": row["review_status"],
                      "primary_cards": claims})
    return {"authority_effect": "None", "node": key, "title": local[key]["title"],
            "match": "Exact primary Lean file path on the frozen guide card", "files": files}


def validate(root, graph, rows):
    guide = read_guide(graph, rows)
    report = audit(graph, rows, guide)
    require(not report["files_without_local_route"], "unrouted local Lean computation source")
    row = next(r for r in rows if r["path"] == graph["guide"]["path"])
    require(row["review_status"] in {"partially_reviewed", "reviewed_in_full"} and row["reviewed_ranges"]
            and NOTE in row["review_notes"] and graph["guide_routes"]["review_note"] == NOTE
            and graph["guide_routes"]["authority_effect"] == "None" and (root/NOTE).is_file(), NOTE)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("node", nargs="?", help="local CMP ID; omit for the whole-guide structural audit")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    rows = list(map(json.loads, (ROOT/graph["source_inventory"]).read_bytes().splitlines()))
    guide = read_guide(graph, rows)
    report = lookup(graph, rows, guide, args.node) if args.node else audit(graph, rows, guide)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    main()

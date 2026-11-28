"""Domain checks for guide routes."""
from collections import Counter
from custody import require
from graphlib import TopologicalSorter
from support.guide_routes import read_guide


NOTE = "derivations/guide_routes.md"


PREFIX = "lean4/Computation/"


KINDS = {"supplies_terms", "derives", "extends_to", "motivates_bridge"}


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


def validate(root, graph, rows):
    guide = read_guide(graph, rows)
    report = audit(graph, rows, guide)
    require(not report["files_without_local_route"], "unrouted local Lean computation source")
    row = next(r for r in rows if r["path"] == graph["guide"]["path"])
    require(row["review_status"] in {"partially_reviewed", "reviewed_in_full"} and row["reviewed_ranges"]
            and NOTE in row["review_notes"] and graph["guide_routes"]["review_note"] == NOTE
            and graph["guide_routes"]["authority_effect"] == "None" and (root/NOTE).is_file(), NOTE)
    return report

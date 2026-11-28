"""Rebuild the row-by-row crosswalk from the frozen paper index and scope readings."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

from check_lean_package import ROOT, require

INDEX = "experiments/computation/computation_program_valuable_papers.jsonl"
NOTE = "derivations/paper_routing.md"
RECORD = "derivations/paper_routing.json"
CHECKER = "code/check_paper_routing.py"
FIELDS = set("id title source_group path valuable utility_tier program_rungs target_tracks_and_nodes "
             "why_valuable_or_not has_lean4 recommended_action".split())
# These numbers are original index lines. Numbered scope documents already have reviewed DAG routes.
POINTERS = {
    1: [10, 13, 14], 2: [17, 28], 3: [1, 2, 4], 4: [7, 18, 22], 5: [1, 7, 10],
    6: [12], 27: [13, 31], 38: [15, 16], 40: [13, 15, 31], 41: [14, 18],
    42: [13, 28], 44: [13, 16], 57: [22, 23], 64: [13, 24], 65: [13, 25, 31],
    70: [13, 25], 71: [0], 72: [0], 73: [0], 98: [0], 99: [27], 100: [27], 101: [0, 27],
}
ROUTE_NODES = {"CMP-000", "CMP-004", "CMP-013", "CMP-028", "CMP-029"}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def checked(row):
    raw = Path(row["location"]).read_bytes()
    require(sha(raw) == row["sha256"] and row["authority_effect"] == "None", row["path"])
    return raw


def build(root, graph, sources):
    inventory = {r["path"]: r for r in sources}
    source = inventory[INDEX]
    raw_lines = checked(source).splitlines()
    require(len(raw_lines) == 114 and source["review_status"] == "reviewed_in_full"
            and source["reviewed_ranges"] == [[1, 114]] and NOTE in source["review_notes"], INDEX)
    bound = json.loads((root / "derivations/openai_math_documents.json").read_bytes())["inputs"]
    require(bound["paper_routing_comparison"]["sha256"] == source["sha256"], INDEX)
    node_ids = {n["id"] for n in graph["nodes"]}
    supplement = json.loads((root / graph["source_snapshot_supplement"]).read_bytes())
    versions = {entry["path"]: entry for entry in supplement["changed_versions"]}
    reviewed = []
    groups, tiers, kinds, matches = (Counter() for _ in range(4))
    used_ids, used_paths = set(), set()
    for line, raw in enumerate(raw_lines, 1):
        item = json.loads(raw)
        key, path = item["id"], item["path"]
        require(set(item) == FIELDS and key not in used_ids and path not in used_paths, (line, key))
        require(all(isinstance(item[k], str) and item[k] for k in FIELDS -
                    {"has_lean4", "valuable", "program_rungs", "target_tracks_and_nodes"}), key)
        require(all(type(item[k]) is bool for k in ("has_lean4", "valuable"))
                and all(isinstance(item[k], list) and all(isinstance(t, str) for t in item[k])
                        for k in ("program_rungs", "target_tracks_and_nodes")), key)
        used_ids.add(key)
        used_paths.add(path)
        groups[item["source_group"]] += 1
        tiers[item["utility_tier"]] += 1
        row = {"line": line, "line_sha256": sha(raw), "id": key, "title": item["title"],
               "source_group": item["source_group"], "original_path": path, "valuable": item["valuable"],
               "original_has_lean4": item["has_lean4"], "tier": item["utility_tier"],
               "authority_effect": "None"}
        tag = re.match(r"\[(\d{3})\]", item["title"])
        routes = ["CMP-" + str(n).zfill(3) for n in POINTERS.get(line, [])]
        if tag:
            family = tag[1]
            require(item["source_group"] == "openai_math_gh" and key.startswith("oai_math_" + family + "_"), key)
            row["family"] = family
            if primary := bound["reviewed"].get(family):
                kind = "numbered_scope_document"
                scope = inventory["openai-math/lean/docs/" + family + ".md"]
                require(scope["id"] == primary["source_id"] and scope["review_status"] == "reviewed_in_full", key)
                checked(scope)
                files = {p.split("#", 1)[0] for p in primary["links"]}
                papers = {p for p in files if p.endswith(".pdf")}
                folder = path.partition("/math/")[2].rstrip("/")
                same = folder in {str(PurePosixPath(p).parent) for p in papers}
                matches[same] += 1
                row.update(scope_source_id=scope["id"], scope_sha256=scope["sha256"],
                           chosen_directory_linked_by_scope=same, linked_manuscript_count=len(papers),
                           distinct_lean_comparators=sorted(p for p in files if "ComparatorChallenges/" in p and p.endswith(".lean")))
                routes = primary["routes"]
            else:
                kind = "numbered_literature_pointer"
        elif path in inventory:
            kind = "inventoried_manuscript"
            origin = inventory[path]
            require(origin["sha256"] in item["why_valuable_or_not"] and origin["review_status"] == "reviewed_in_full", path)
            later = versions[path]
            require(later["original_source_id"] == origin["id"] and later["original_sha256"] == origin["sha256"]
                    and later["review_status"] == "reviewed_in_full" and later["authority_effect"] == "None", path)
            row.update(manuscript_source_id=origin["id"], manuscript_sha256=sha(checked(origin)),
                       later_revision=supplement["revision"], later_sha256=later["sha256"],
                       later_review=later["review_note"])
        elif line >= 112:
            kind = "subject_group_summary"
        elif not item["valuable"]:
            kind = "individual_scope_exclusion"
        else:
            kind = "research_or_method_pointer"
        require(set(routes) <= node_ids and (routes or kind in {"numbered_scope_document", "individual_scope_exclusion", "subject_group_summary"}), key)
        row.update(kind=kind, comparison_nodes=routes)
        kinds[kind] += 1
        reviewed.append(row)
    require(matches == {True: 65, False: 13} and kinds["numbered_literature_pointer"] == 10, "numbered scope joins")
    require(reviewed[67]["family"] == "379" and reviewed[67]["linked_manuscript_count"] == 7
            and len(reviewed[67]["distinct_lean_comparators"]) == 8, "family 379 counts")
    require(reviewed[15]["family"] == "107" and reviewed[15]["linked_manuscript_count"] == 4, "family 107 count")
    require(graph["paper_routing"] == RECORD, RECORD)
    linked = set()
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get("paper_routing")
        if route:
            require(route["review_note"] == NOTE and NOTE in node["review_notes"] and route["receipt"] == RECORD
                    and route["authority_effect"] == "None" and source["id"] in route["source_refs"], node["id"])
            linked.add(node["id"])
    require(linked == ROUTE_NODES, "paper index routes")
    return {"authority_effect": "None", "source_id": source["id"], "sha256": source["sha256"],
            "openai_scope_revision": bound["revision"], "groups": dict(groups), "tiers": dict(tiers),
            "kinds": dict(kinds), "same_manuscript_directory": matches[True],
            "other_manuscript_directory": matches[False], "rows": reviewed,
            "local_sha256": {p: sha((root / p).read_bytes()) for p in [CHECKER, NOTE]}}


def validate(root, graph, sources):
    require(build(root, graph, sources) == json.loads((root / RECORD).read_bytes()), RECORD)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    result = build(ROOT, graph, sources)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    require(result == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print("Checked 114 distinct rows, 78 scope joins, and three directly credited local manuscripts.")

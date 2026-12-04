"""Look up an obligation in the pinned guide by its original Lean source."""
import argparse
from collections import defaultdict
import json
import sys
from custody import load_context, require
from claims.guide_routes import PREFIX, audit, indexed
from support.guide_routes import read_guide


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("node", nargs="?", help="local CMP ID; omit for the whole-guide structural audit")
    args = parser.parse_args()
    graph, rows = load_context()
    guide = read_guide(graph, rows)
    report = lookup(graph, rows, guide, args.node) if args.node else audit(graph, rows, guide)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    main()

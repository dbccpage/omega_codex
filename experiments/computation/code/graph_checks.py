"""Check graph topology, terms, representations and reading coverage."""


def validate(root, graph, sources):
    source_ids = {s["id"] for s in sources}
    nodes = {n["id"]: n for n in graph["nodes"]}
    if len(nodes) != len(graph["nodes"]) or len(source_ids) != len(sources):
        raise ValueError("duplicate identifiers")
    terms = {t["id"] for t in graph["terms_catalog"]}
    incoming = {key: 0 for key in nodes}
    outgoing = {key: [] for key in nodes}
    for edge in graph["edges"]:
        if edge["from"] not in nodes or edge["to"] not in nodes:
            raise ValueError("dangling edge")
        if edge["kind"] not in graph["edge_kinds"] or not edge["note"]:
            raise ValueError("unexplained edge")
        if not set(edge.get("source_refs", [])).issubset(source_ids):
            raise ValueError("missing source for edge")
        incoming[edge["to"]] += 1
        outgoing[edge["from"]].append(edge["to"])
    ready = [key for key in nodes if incoming[key] == 0]
    seen = []
    while ready:
        key = ready.pop()
        seen.append(key)
        for target in outgoing[key]:
            incoming[target] -= 1
            if incoming[target] == 0:
                ready.append(target)
    if len(seen) != len(nodes):
        raise ValueError("cycle")
    for node in nodes.values():
        if node["authority_effect"] != "None":
            raise ValueError("authority effect changed")
        if not set(node["holds_on"]).issubset(terms):
            raise ValueError("undefined terms")
        for comparison in node.get("supplemental_evidence", {}).values():
            if (not set(comparison.get("holds_on", [])).issubset(terms)
                    or not set(comparison.get("source_refs", [])).issubset(source_ids)):
                raise ValueError("undefined comparison terms or sources at " + node["id"])
        if not set(node["source_refs"]).issubset(source_ids):
            raise ValueError("missing source")
        card = root / node["artifacts"]["derivation_card"]
        if not card.is_file():
            raise ValueError("missing card")
        for field in ("prose", "math", "lean", "rust"):
            if field not in node["evidence"]:
                raise ValueError("missing representation")
        if node["bucket"] != "OWED":
            raise ValueError("every research obligation must remain OWED")
    counts = {status: sum(row["review_status"] == status for row in sources)
              for status in ("reviewed_in_full", "partially_reviewed", "pending")}
    if sum(counts.values()) != len(sources) or graph["review_totals"] != {"inventory": len(sources), **counts}:
        raise ValueError("source review totals differ from inventory")

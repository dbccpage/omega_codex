"""Check graph topology, terms, representations and reading coverage."""


import json

from custody import revision_bytes


# PR 611 fixed the intake. Reading a file may advance its status and ranges.
INTAKE_REVISION = "3bc4b7950af6b5bfb66d1ef53cf3acfc9cdd051f"


def check_requested_readings(root, graph, sources):
    frozen = revision_bytes({"source_root": str(root.parents[3])}, INTAKE_REVISION,
                            "experiments/computation/source_inventory.jsonl")
    intake = {r["id"]: r for r in map(json.loads, frozen.splitlines())}
    roots = {tag for original in intake.values() for tag in original["scopes"]
             if tag.startswith(("experiments/", "lean4/"))}
    supplement = json.loads((root / graph["source_snapshot_supplement"]).read_bytes())
    if sorted(roots) != sorted(supplement["roots"]):
        raise ValueError("requested directories differ from the frozen intake")
    scopes = [*sorted(roots), "catalog_248", "openai_math_248"]
    expected = {key for key, item in intake.items() if set(scopes).intersection(item["scopes"])}
    seen = set()
    counts = dict.fromkeys(scopes, 0)
    distinct = 0
    for row in sources:
        matched = counts.keys() & row["scopes"]
        if not matched:
            continue
        original = intake.get(row["id"])
        identity = ("path", "sha256", "format", "size_bytes", "line_count", "page_count", "scopes")
        if original is None or any(type(row.get(k)) is not type(original.get(k)) or
                                   row.get(k) != original.get(k) for k in identity):
            raise ValueError(f"{row['id']}: requested source differs from frozen intake")
        seen.add(row["id"])
        distinct += 1
        for scope in matched:
            counts[scope] += 1
        if row["authority_effect"] != "None" or row["review_status"] != "reviewed_in_full":
            raise ValueError(f"{row['id']}: requested reading is open or authority changed")
        if row["format"] == "binary":
            covered = row.get("reviewed_bytes", row.get("reviewed_byte_ranges_half_open"))
            complete = (covered == [[0, row["size_bytes"]]]
                        and all(type(n) is int for n in covered[0]))
        elif row["format"] == "pdf":
            pages = row["reviewed_pages"]
            complete = (pages == [[1, row["page_count"]]] and all(type(n) is int for n in pages[0]))
        else:
            next_line = 1
            for start, end in row["reviewed_ranges"]:
                if type(start) is not int or type(end) is not int or start != next_line or end < start:
                    raise ValueError(f"{row['id']}: gap or overlap in reading ranges")
                next_line = end + 1
            complete = next_line == row["line_count"] + 1
        if not complete:
            raise ValueError(f"{row['id']}: incomplete reading extent")
    actual = {"scopes": counts, "distinct_sources": distinct}
    if seen != expected or distinct != len(expected) or actual != graph["requested_source_review"]:
        raise ValueError("requested source coverage differs from inventory")
    return actual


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
    return check_requested_readings(root, graph, sources)

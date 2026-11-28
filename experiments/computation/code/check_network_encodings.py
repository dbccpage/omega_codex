"""Check the paper and coding network readings against their pinned imports and finite spelling examples."""
import hashlib
from itertools import permutations, product
import json
from pathlib import Path

from check_lean_package import ROOT, require
from external_imports import digest, header

NOTE = "derivations/network_encodings.md"
RECORD = "derivations/network_encodings.json"
PREFIX = "experiments/anthropic_math_ideas/eth/proof/networks/"
REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
ROUTES = {
    "CMP-009": (
        "Coding/Defs",
        "Coding/Padding",
        "Coding/Grid",
        "Coding/GridDefs",
        "Coding/Occ",
    ),
    "CMP-010": (
        "Paper/SecNetworks_Model",
        "Coding/SetForm",
        "Coding/Sets",
    ),
    "CMP-013": (
        "Paper/SecLevel_Grid",
        "Paper/SecLevel_Recursion",
        "Paper/SecNetworks_Model",
        "Paper/SecNetworks_Networks",
        "Paper/SecPseudocode_Algorithm",
        "Coding/OccMore",
    ),
    "CMP-015": (
        "Coding/SetForm",
        "Coding/Sets",
        "Coding/OccMore",
        "Paper/SecProof_Proof",
    ),
    "CMP-016": (
        "Coding/Occ",
        "Coding/OccLists",
        "Coding/OccLinks",
        "Coding/OccTests",
        "Paper/SecProof_Proof",
    ),
    "CMP-018": (
        "Coding/Occ",
        "Coding/OccMore",
        "Coding/OccTests",
        "Coding/Padding",
        "Paper/SecNetworks_Networks",
    ),
    "CMP-022": (
        "Paper/SecNetworks_DefFactor",
        "Paper/SecCrossing_Crossing",
        "Coding/GridDefs",
        "Coding/Grid",
    ),
}


def occurrence_counts(clauses):
    # One clause per cluster. Consecutive occurrences of the same variable share a bit.
    last = {}
    links = []
    for i, clause in enumerate(clauses):
        for j, (var, _) in enumerate(clause):
            here = 3*i + j
            if var in last:
                links.append((last[var], here))
            last[var] = here
    incident = [0] * len(clauses)
    for u, v in links:
        if u // 3 != v // 3:
            incident[u // 3] += 1
            incident[v // 3] += 1
    bare_count = sum(all(any(values[var] == sign for var, sign in clause) for clause in clauses)
                     for values in (dict(zip(sorted(last), bits)) for bits in product((0, 1), repeat=len(last))))
    padded = free = 0
    for bits in product((0, 1), repeat=3*len(clauses)):
        if any(bits[u] != bits[v] for u, v in links):
            continue
        if not all(any(bits[3*i+j] == sign for j, (_, sign) in enumerate(clause)) for i, clause in enumerate(clauses)):
            continue
        free += 1
        if all(not bits[3*i+j] for i, clause in enumerate(clauses) for j in range(len(clause), 3)):
            padded += 1
    return {"incident": incident, "links": len(links), "semantic": bare_count, "zero_padded": padded, "free": free}


def examples():
    results = {}
    for order in permutations("ABC"):
        for reverse in (False, True):
            b = [(0, 0), (1, 1)]
            clauses = {"A": [(0, 1)], "B": b[::-1] if reverse else b, "C": [(1, 1)]}
            r = occurrence_counts([clauses[k] for k in order])
            require(r["semantic"] == r["zero_padded"] == 1 and r["free"] == 32 and r["links"] == 2, order)
            results["".join(order) + (" reversed B" if reverse else "")] = r
    require(results["ABC"]["incident"] == [1, 2, 1] and results["BAC"]["incident"] == [2, 1, 1], "named cluster")
    sharp = occurrence_counts([[(0,1),(1,1),(2,1)], [(0,0),(1,1),(2,1)], [(0,1),(1,0),(2,1)]])
    require(sharp == {"incident": [3,6,3], "links": 6, "semantic": 5, "zero_padded": 5, "free": 5}, "sixExample")
    grids = []
    for column in (False, True):
        for axis in range(2):
            # Two four-slot words; the self slot is indexed by the point's row-major position.
            zeros = [4*x + (2*x + axis if column else 2*axis + x) for x in range(2)]
            legal = {b for b in product((0, 1), repeat=8) if not any(b[i] for i in zeros)}
            images = set()
            for word in product((0, 1), repeat=6):
                payload = iter(word)
                images.add(tuple(0 if i in zeros else next(payload) for i in range(8)))
            require(len(legal) == 64 and legal == images, "grid image")
            grids.append({"column": column, "axis": axis, "self_slots": zeros, "image_size": len(images)})
    return {"spellings": results, "source_three_clause_example": sharp, "grid_2x2_width_one": grids}


def record(root, graph, sources):
    rel = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / rel["imports"]).read_bytes()
    require(rel["revision"] == REVISION and digest(ledger) == rel["imports_sha256"], "external imports")
    by_id = {e["source_id"]: e for e in map(json.loads, ledger.splitlines())}
    packages = (PREFIX + "Coding/", PREFIX + "Paper/")
    modules = {}
    for row in sources:
        path = row["path"]
        if not path.startswith(packages):
            require(NOTE not in row["review_notes"], path)
            continue
        name = path.removeprefix(PREFIX).removesuffix(".lean")
        raw = Path(row["location"]).read_bytes()
        source = raw.decode("utf-8-sig")
        snap = row["git_snapshot"]
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
        require(path.endswith(".lean") and row["review_status"] == "reviewed_in_full" and NOTE in row["review_notes"]
                and row["reviewed_ranges"] == [[1,row["line_count"]]] and row["line_count"] == len(source.splitlines())
                and row["authority_effect"] == "None" and row["network_encoding_reading"].strip()
                and len(raw) == row["size_bytes"] and digest(raw) == row["sha256"]
                and snap["revision"] == REVISION and snap["blob"] == blob
                and snap["path"] == "eth/proof/networks/" + name + ".lean", path)
        entry = by_id[row["id"]]
        prelude, observed = header(source)
        require(entry["package"] == "eth" and entry["module"] == name.replace("/", ".")
                and entry["authority_effect"] == "None" and entry["implicit_init"] == (not prelude)
                and [(e["line"], e["qualifier"], e["module"]) for e in entry["imports"]] == observed
                and all(e["target"] for e in entry["imports"]), path)
        modules[name] = {"id": row["id"], "upstream_path": snap["path"], "git_blob": blob,
                         "sha256": row["sha256"], "full_range": [1,row["line_count"]], "imports": entry["imports"],
                         "implicit_init": not prelude, "reading": row["network_encoding_reading"]}
    require(len(modules) == 19 and sum(m.startswith("Paper/") for m in modules) == 8, "network coverage")
    routes = {}
    for n in graph["nodes"]:
        route = n.get("supplemental_evidence", {}).get("network_encodings")
        if route is None:
            continue
        key = n["id"]
        names = modules.keys() if key == "CMP-029" else ROUTES[key]
        refs = sorted(modules[m]["id"] for m in names)
        require(route["source_refs"] == refs and set(refs) <= set(n["source_refs"]) and route["review_note"] == NOTE
                and NOTE in n["review_notes"] and route["authority_effect"] == "None" and route["receipt"] == RECORD
                and route["scope"].strip(), key)
        routes[key] = route
    require(set(routes) == set(ROUTES) | {"CMP-029"} and graph["network_encodings"] == RECORD, RECORD)
    files = [NOTE, "code/check_network_encodings.py", "code/external_imports.py", "code/check_lean_package.py",
             "code/EdgeReports.lean", "code/edge_reports.rs", graph["edge_reports"]]
    return {"authority_effect": "None", "upstream": rel["upstream"], "upstream_revision": REVISION,
            "credit": rel["credit"], "imports_sha256": rel["imports_sha256"], "guide_sha256": graph["guide"]["sha256"],
            "modules": modules, "routes": routes, "examples": examples(),
            "local_sha256": {f: digest((root / f).read_bytes()) for f in files}}


def validate(root, graph, sources):
    require(record(root, graph, sources) == json.loads((root / RECORD).read_bytes()), RECORD)


if __name__ == "__main__":
    g = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = list(map(json.loads, (ROOT / g["source_inventory"]).read_bytes().splitlines()))
    validate(ROOT, g, rows)
    print("19 source readings, 12 formula spellings, the capacity-six example and 4 grid images checked.")

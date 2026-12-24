"""Domain checks for catalog projection."""
from collections import Counter
from custody import digest
from custody import require
from support.eth_statements import checked
import json
import re
import subprocess


NOTE = "derivations/catalog_projection.md"


RECORD = "derivations/catalog_projection_evidence.json"


LEAN = "code/CatalogProjection.lean"


RUST = "code/catalog_projection.rs"


QUEUE = "lean4/Computation/FaultToleranceRecurrences.lean"


QUEUE_RECEIPT = ("dag/derivations/29_computation/evidence/lean_receipts/"
                 "computation_fault_tolerance_recurrences_verification.json")


REFERENCES = [
    ("C", 40, 10, "no repair rate bounds"), ("C", 40, 63, "lam > 0"),
    ("D", 1, 17, "implication from that antecedent"), ("D", 7, 14, "lam > 0"),
    ("D", 16, 14, "unbounded for every supply"), ("E", 52, 112, "two edges sharing a vertex"),
]


def queue_source(graph, row):
    data = checked(row)
    lines = data.decode("utf8").splitlines()
    revision = graph["guide"]["repository_revision"]
    raw = subprocess.check_output(["git", "-C", graph["source_root"], "show",
                                   revision + ":" + QUEUE_RECEIPT])
    receipt = json.loads(raw)
    declarations = re.findall(r"^theorem (\w+)", data.decode("utf8"), re.M)
    require(receipt["source"] == QUEUE and receipt["source_sha256"] == digest(data)
            and receipt["verified"] is True and receipt["toolchain"] == "leanprover/lean4:v4.33.0"
            and receipt["direct_imports"] == receipt["import_closure"] == {}
            and list(receipt["dependencies"]) == declarations and len(declarations) == 68
            and receipt["theorems_checked"] == 68, QUEUE_RECEIPT)
    require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1,len(lines)]]
            and NOTE in row["review_notes"], QUEUE)
    for line, anchor in [(182, "(hL : 0 < L)"), (598, "0 < E k"), (936, "(hL : 0 < L)")]:
        require(anchor in lines[line-1], f"{QUEUE}:{line}")
    return {"path": QUEUE, "source_id": row["id"], "sha256": digest(data),
            "receipt_revision": revision, "receipt_path": QUEUE_RECEIPT,
            "receipt_sha256": digest(raw), "theorems": len(declarations),
            "axiom_dependencies": receipt["dependencies"]}


def inputs(root, graph, sources):
    inventory = {s["path"]: s for s in sources}
    catalog = [s for s in sources if "catalog_248" in s["scopes"]]
    require(len(catalog) == 248, "catalog membership")
    for source in catalog:
        count = len(checked(source).decode("utf-8-sig").splitlines())
        require(count == source["line_count"] and source["review_status"] == "reviewed_in_full"
                and source["reviewed_ranges"] == [[1, count]], source["path"])
    node_ids = {n["id"] for n in graph["nodes"]}
    source_map = json.loads((root / graph["reader_source_evidence"]).read_bytes())
    reader_entries = {}
    reviews = {}
    for letter, count in zip("CDE", [67, 67, 95]):
        path = f"experiments/z_jhc/_encyclopedia_intake/reader_{letter}.md"
        row = inventory[path]
        data = checked(row)
        lines = data.decode("utf-8-sig").splitlines()
        require(row["reviewed_ranges"] == [[1, len(lines)]] and NOTE in row["review_notes"],
                path)
        entries = [e for e in source_map["entries"] if e["reader"] == letter]
        require(len(entries) == count and all(e["reader_source_id"] == row["id"]
                for e in entries), path)
        groups = row["catalog_review"]["entry_groups"]
        ordinals = []
        for group in groups:
            first, last = group["entries"]
            require(1 <= first <= last <= count and group["assessment"] and group["nodes"]
                    and set(group["nodes"]) <= node_ids, path)
            require(group["lines"] == [entries[first-1]["lines"][0], entries[last-1]["lines"][1]],
                    path)
            ordinals.extend(range(first, last + 1))
        require(ordinals == list(range(1, count+1)) and [line for line in lines if line.strip()][-2] == f"FILES {count}", path)
        if letter == "D":
            require("only if a Primcodable" in lines[-1], "D synthesis qualifier")
        reviews[letter] = {"source_id": row["id"], "sha256": digest(data), "lines": len(lines),
                           "entries": count, "entry_groups_sha256": digest(json.dumps(
                               groups, ensure_ascii=False, sort_keys=True).encode())}
        reader_entries[letter] = entries
    spans = []
    for letter, ordinal, line, anchor in REFERENCES:
        entry = reader_entries[letter][ordinal-1]
        spec = entry["revision"] + ":" + entry["canonical_path"]
        prefix = ["git", "-C", graph["source_root"]]
        oid = subprocess.check_output(prefix + ["rev-parse", spec], encoding="utf8").strip()
        require(oid == entry["git_blob"], spec)
        raw = subprocess.check_output(prefix + ["cat-file", "blob", oid])
        require(anchor in raw.decode("utf8").splitlines()[line-1], spec)
        spans.append({"reader": letter, "entry": ordinal, "reader_lines": entry["lines"],
                      "revision": entry["revision"], "path": entry["canonical_path"],
                      "git_blob": oid, "line": line, "checked_text": anchor})
    routes = {n["id"]: n["supplemental_evidence"]["catalog_projection"] for n in graph["nodes"]
              if "catalog_projection" in n.get("supplemental_evidence", {})}
    require(set(routes) == {"CMP-002","CMP-003","CMP-008","CMP-009","CMP-011","CMP-012","CMP-025"}
            and all(r["receipt"] == RECORD and r["review_note"] == NOTE
                    and r["authority_effect"] == "None" and r["source_refs"] for r in routes.values()),
            "catalog projection routes")
    return {"authority_effect": "None", "catalog_files": len(catalog),
            "catalog_formats": dict(Counter(s["format"] for s in catalog)),
            "reader_reviews": reviews, "source_comparisons": spans, "routes": routes,
            "archived_queue_source": queue_source(graph, inventory[QUEUE]),
            "source_map_sha256": digest((root / graph["reader_source_evidence"]).read_bytes()),
            "local_sha256": {p: digest((root / p).read_bytes())
                             for p in [NOTE, LEAN, RUST, "code/check_catalog_projection.py"]}}

"""Domain checks for catalog limits."""
from custody import digest
from custody import require
from pathlib import Path
import json
import re


NOTE = "derivations/catalog_limits.md"


RECORD = "derivations/catalog_limits_evidence.json"


LEAN = "code/CatalogLimits.lean"


RUST = "code/catalog_limits.rs"


TESTS = ["amplification_uses_both_denominators", "exactly_the_canonical_token_streams_parse", "positive_noise_can_retain_contrast",
         "same_sharp_bound_opposite_orbits"]


DECLARATIONS = ["amplification_fraction", "sharp_overhead_bound", "tail_shift", "first_high_decays", "constant_high_diverges",
                "no_threshold_classifier_from_bound", "retained_identity", "retained_above_half",
                "accepted_rules_canonical", "accepted_machine_iff"]


LOCAL_FILES = [LEAN, RUST, "code/check_catalog_limits.py", "code/check_stack_projection.py",
               "code/check_lean_package.py"]


def card_record(row):
    raw = Path(row["location"]).read_bytes()
    require(digest(raw) == row["sha256"], row["path"])
    lines = raw.decode("utf-8-sig").splitlines()
    number = int(re.search(r"/tfq_(\d+)_", row["path"])[1])
    headings = [(i, line) for i, line in enumerate(lines, 1) if re.match(r"^#{2,3} ", line)]
    witness_headers = {"### Python Checks": "python", "### Rust Certifiers": "rust",
                       "### Lean 4 Theorems": "lean"}
    witnesses = {}
    for j, (start, heading) in enumerate(headings):
        if heading not in witness_headers:
            continue
        end = headings[j + 1][0] - 1 if j + 1 < len(headings) else len(lines)
        refs = [line.strip().strip("- \x60") for line in lines[start:end] if line.lstrip().startswith("- \x60")]
        witnesses[witness_headers[heading]] = {"lines": [start, end], "count": len(refs),
                                               "rust_paths": sum(".rs::" in ref for ref in refs)}
    def field(prefix):
        return next(line.split("**: ", 1)[1].strip() for line in lines if line.startswith("> **" + prefix))

    review = row["catalog_assessment"]
    require(row["reviewed_ranges"] == [[1, len(lines)]] and NOTE in row["review_notes"]
            and row["review_status"] == "reviewed_in_full" and review["scope"], row["id"])
    return {"tfq": number, "source_id": row["id"], "sha256": row["sha256"], "source_path": row["path"],
            "source_lineage": field("Source record"), "parent_as_published": field("Parent Derivation"),
            "headings_at_lines": dict((heading, start) for start, heading in headings),
            "witness_fields_as_published": witnesses, **review}


def source_bindings(graph, rows):
    cards = sorted((card_record(row) for row in rows if "catalog_assessment" in row), key=lambda c: c["tfq"])
    require([c["tfq"] for c in cards] == list(range(1314, 1365)), "catalog coverage")
    nodes = {n["id"] for n in graph["nodes"]}
    require(all(c["nodes"] and set(c["nodes"]) <= nodes for c in cards), "catalog claim references")
    selected = {r["path"]: r for r in rows if "catalog_limits_ranges" in r}
    bindings = {}
    for key, row in selected.items():
        raw = Path(row["location"]).read_bytes()
        require(digest(raw) == row["sha256"], key)
        lines = raw.decode("utf-8-sig").splitlines()
        spans = row["catalog_limits_ranges"]
        for a, b in spans:
            require(1 <= a <= b <= len(lines) and any(x <= a <= b <= y for x,y in row["reviewed_ranges"]), key)
        bindings[key] = {"source_id": row["id"], "sha256": row["sha256"], "read_spans": spans}
    return cards, bindings


def validate(root, graph, rows):
    receipt = json.loads((root / graph["catalog_limits_evidence"]).read_bytes())
    cards, sources = source_bindings(graph, rows)
    require(receipt["cards"] == cards and receipt["sources"] == sources and receipt["authority_effect"] == "None"
            and receipt["guide_revision"] == graph["guide"]["repository_revision"] and receipt["review_note"] == NOTE,
            "review receipt mismatch")
    require(receipt["local_sha256"] == {p: digest((root / p).read_bytes()) for p in LOCAL_FILES}
            and receipt["rust_tests"] == TESTS and set(receipt["axioms_by_declaration"])
            == {"ComputationReview." + n for n in DECLARATIONS} and
            all(set(xs) <= {"propext", "Quot.sound"} for xs in receipt["axioms_by_declaration"].values()),
            "replay inputs or declarations differ")
    for node in graph["nodes"]:
        expected = {c["source_id"] for c in cards if node["id"] in c["nodes"]}
        block = node.get("catalog_review", {})
        if expected:
            require(expected <= set(node["source_refs"]) and set(block["card_sources"]) == expected
                    and block["note"] == NOTE and block["receipt"] == RECORD and block["authority_effect"] == "None",
                    node["id"])
    return len(cards)

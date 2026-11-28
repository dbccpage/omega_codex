"""Replay the local catalog comparisons from the pinned Lean sources and Rust controls."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require
from check_stack_projection import digest, rust_controls

NOTE = "derivations/catalog_limits.md"
RECORD = "derivations/catalog_limits_evidence.json"
LEAN = "code/CatalogLimits.lean"
RUST = "code/catalog_limits.rs"
MODULES = ("FaultToleranceRecurrences", "AuthorizationMachines")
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


def replay(graph, rows):
    host = ROOT.parents[1]
    version = subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip()
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0" and
            version == json.loads((ROOT / graph["prediction_history_evidence"]).read_bytes())["lean_version"],
            "compiler version differs from the pinned toolchain")
    cards, sources = source_bindings(graph, rows)
    by_path = {row["path"]: row for row in rows}
    # Only the two core sources are visible in the temporary project library.
    code = (ROOT / LEAN).read_text(encoding="utf8")
    require(re.findall(r"^import (\S+)", code, re.M) == ["Computation." + m for m in MODULES], LEAN)
    require(re.findall(r"^theorem (\w+)", code, re.M) == DECLARATIONS, LEAN)
    names = ["ComputationReview." + n for n in DECLARATIONS]
    with tempfile.TemporaryDirectory() as temp:
        sources_dir = Path(temp) / "src"
        library = Path(temp) / "lib"
        (sources_dir / "Computation").mkdir(parents=True)
        (library / "Computation").mkdir(parents=True)
        for module in MODULES:
            path = f"lean4/Computation/{module}.lean"
            raw = Path(by_path[path]["location"]).read_bytes()
            require(digest(raw) == sources[path]["sha256"] and
                    not re.search(rb"^\s*(?:(?:public|private|meta)\s+)*import\b", raw, re.M), path)
            src = sources_dir / "Computation" / (module + ".lean")
            src.write_bytes(raw)
            target = library / "Computation" / (module + ".olean")
            subprocess.run(["lean", "-R", str(sources_dir), "-o", str(target), str(src)], cwd=host, check=True)
        output = lean(code + "\n" + "\n".join("#print axioms " + n for n in names), host, library)
    deps = {}
    for line in output.strip().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(m is not None, line)
        deps[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    require(list(deps) == names and all(set(used) <= {"propext", "Quot.sound"} for used in deps.values()), LEAN)
    rust_controls(RUST, TESTS)
    return {"authority_effect": "None", "guide_revision": graph["guide"]["repository_revision"],
            "review_note": NOTE, "lean_version": version, "direct_imports": ["Computation." + m for m in MODULES],
            "transitive_source_import": "Lean Init via the pinned core prelude",
            "axioms_by_declaration": deps, "rust_tests": TESTS,
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "local_sha256": {p: digest((ROOT / p).read_bytes()) for p in LOCAL_FILES},
            "sources": sources, "cards": cards}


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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    result = replay(graph, rows)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(result == json.loads((ROOT / RECORD).read_bytes()), "catalog limits replay differs")
    print(f"Checked {len(result['cards'])} catalog cards, {len(DECLARATIONS)} Lean declarations and {len(TESTS)} Rust tests.")

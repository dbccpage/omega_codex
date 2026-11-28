"""Validate pinned source readings, graph routes and finite grid proofs."""

import hashlib
import json
from pathlib import Path
import subprocess

from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_stack_projection import rust_controls
from external_imports import digest, header

NOTE = "derivations/grid_patterns.md"
RECORD = "derivations/grid_patterns.json"
LEAN = "code/GridPatterns.lean"
RUST = "code/grid_patterns.rs"
REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
PREFIX = "experiments/anthropic_math_ideas/eth/proof/"
STATEMENT = "statements/EightSquareStatement"
GROUPS = {
    "groundwork": ["Groundwork/Grid/" + n for n in ("Defs", "Expand", "RowNet", "Grid", "Size")],
    "grid": ["Eight/SecLevel_" + n for n in ("GridDefs", "Grid", "GridWords")],
    "crossing": ["Eight/SecCrossing_" + n for n in ("PolyDefs", "FactDefs", "LemPieces", "Identity", "Blocks", "PiecesAC")],
    "appendix": ["Eight/App_Pieces", "Eight/App_Rate"],
    "level": ["Eight/Level/" + n for n in ("Defs", "Arith", "Pieces", "Cert", "Min", "Presents", "End", "SecPseudocode")],
    "limit": ["Eight/SecLevel_EStar", "Eight/SecPseudocode_Levels"],
}
MODULES = sorted(n for group in GROUPS.values() for n in group)
ROUTES = {
    "CMP-009": ["Eight/SecLevel_GridWords", "Groundwork/Grid/Grid", "Eight/SecCrossing_Blocks"],
    "CMP-013": ["Groundwork/Grid/Size", "Eight/Level/Min", "Eight/Level/Defs", "Eight/Level/Arith",
                "Eight/Level/Cert", "Eight/Level/Presents"],
    "CMP-018": ["Groundwork/Grid/Expand", "Eight/SecCrossing_Identity", "Eight/SecCrossing_Blocks",
                "Eight/SecCrossing_PiecesAC", "Eight/SecLevel_Grid"],
    "CMP-022": ["Groundwork/Grid/Defs", "Groundwork/Grid/RowNet", "Eight/SecCrossing_FactDefs", "Eight/Level/Pieces"],
    "CMP-029": MODULES,
}
EXPECTED = {
    "width_three": [], "global_charge": ["Quot.sound", "propext"],
    "same_charge": [], "named_row_load": [], "opposite_terms": ["propext"],
    "no_cost_decoder": ["Quot.sound", "propext"],
}
TESTS = ["block_sum", "network_choice", "signed_fibers"]


def pinned_sources(root, graph, sources, modules, note, reading_field):
    rel = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / rel["imports"]).read_bytes()
    require(rel["revision"] == REV and rel["imports_sha256"] == digest(ledger), "import ledger")
    imports = {e["source_id"]: e for e in map(json.loads, ledger.splitlines())}
    rows = {r["path"]: r for r in sources}
    result = {}
    for name in modules:
        module = name if name == STATEMENT else "networks/" + name
        row = rows[PREFIX + module + ".lean"]
        raw = Path(row["location"]).read_bytes()
        src = raw.decode("utf-8-sig")
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
        snap = row["git_snapshot"]
        require(row["review_status"] == "reviewed_in_full" and row["authority_effect"] == "None"
                and row["reviewed_ranges"] == [[1,len(src.splitlines())]] and row["line_count"] == len(src.splitlines())
                and len(raw) == row["size_bytes"] and row["sha256"] == digest(raw)
                and snap["revision"] == REV and snap["blob"] == blob and snap["path"] == "eth/proof/" + module + ".lean", name)
        entry = imports[row["id"]]
        prelude, observed = header(src)
        expected_module = name.split("/")[-1] if name == STATEMENT else name.replace("/", ".")
        require(entry["module"] == expected_module, name)
        require(entry["package"] == "eth" and entry["implicit_init"] == (not prelude)
                and entry["authority_effect"] == "None" and all(e["target"] for e in entry["imports"])
                and observed == [(e["line"],e["qualifier"],e["module"]) for e in entry["imports"]], name)
        if name != STATEMENT:
            require(note in row["review_notes"] and row[reading_field].strip(), name)
        result[name] = {"id": row["id"], "git_blob": blob, "sha256": digest(raw), "path": snap["path"],
                        "range": [1,row["line_count"]], "reading": row.get(reading_field, "Previously reviewed definitions of the pieces and widths."),
                        "imports": entry["imports"], "implicit_init": not prelude}
    return result, {"upstream": rel["upstream"], "credit": rel["credit"], "revision": REV,
                    "imports_sha256": digest(ledger), "guide_sha256": graph["guide"]["sha256"]}


def inputs(root, graph, sources):
    result, attribution = pinned_sources(root, graph, sources, [*MODULES, STATEMENT], NOTE, "grid_pattern_reading")
    routes = {}
    for n in graph["nodes"]:
        data = n.get("supplemental_evidence", {}).get("grid_patterns")
        if n["id"] not in ROUTES:
            require(data is None, n["id"])
            continue
        ids = sorted(result[m]["id"] for m in [*ROUTES[n["id"]], STATEMENT])
        require(isinstance(data, dict) and data["source_refs"] == ids and set(ids) <= set(n["source_refs"])
                and NOTE in n["review_notes"] and data["review_note"] == NOTE and data["receipt"] == RECORD
                and data["authority_effect"] == "None" and data["scope"].strip(), n["id"])
        routes[n["id"]] = data
    require(set(routes) == set(ROUTES) and graph["grid_patterns"] == RECORD, RECORD)
    local = [NOTE, LEAN, RUST, "code/check_grid_patterns.py", "code/check_lean_package.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/external_imports.py"]
    return {**attribution, "sources": result, "routes": routes,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in local}}


def replay(root):
    axioms = declarations(root, LEAN, list(EXPECTED), "GridPatterns")
    rust_controls(RUST, TESTS)
    host = root.parents[1]
    return {"axioms": axioms, "tests": TESTS, "lean_sha256": digest((root / LEAN).read_bytes()),
            "rust_sha256": digest((root / RUST).read_bytes()),
            "lean": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
            "rust": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root / RECORD).read_bytes())
    refs = inputs(root, graph, sources)
    require(receipt["inputs"] == refs and receipt["authority_effect"] == "None", RECORD)
    native = receipt["native"]
    require(native["axioms"] == {"ComputationReview.GridPatterns." + k: v for k,v in EXPECTED.items()}
            and native["tests"] == TESTS and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc ") and native["rust_sha256"] == refs["local_sha256"][RUST]
            and native["lean_sha256"] == refs["local_sha256"][LEAN], "grid native checks")


if __name__ == "__main__":
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = list(map(json.loads, (ROOT / graph["source_inventory"]).read_bytes().splitlines()))
    receipt = json.loads((ROOT / RECORD).read_bytes())
    validate(ROOT, graph, rows, receipt)
    require(replay(ROOT) == receipt["native"], "native replay differs")
    print("Verified the 26 grid readings, their statement source, six Lean declarations and three Rust tests.")

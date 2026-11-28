"""Check the original DER-189 and the soundness of report-only three-valued policies."""

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, require
from check_round_prediction import declarations
from check_sorting_thresholds import archive
from check_stack_projection import rust_controls
from external_imports import digest
from guide_routes import read_guide

NOTE = "derivations/report_verdicts.md"
RECORD = "derivations/report_verdicts.json"
LEAN = "code/ReportVerdicts.lean"
RUST = "code/report_verdicts.rs"
SOURCE = "lean4/Computation/AuthorizationBoundary.lean"
IMPORT = "lean4/ZeroEquivalence.lean"
PRIMITIVE = "lean4/PrimitiveDifference.lean"
THEOREMS = ["sound_iff", "mixed_forces_unresolved", "attained_iff", "strongest_is_sound", "unseen_allows_any"]
TESTS = ["every_sound_policy_is_bounded_on_attained_reports", "one_mixed_fiber_leaves_only_two_sound_policies",
         "unseen_report_is_unconstrained"]
QUOTIENT_THEOREMS = {"pd_quotient_total_decision_requires_zeroRel_constancy",
                     "pd_quotient_split_blocks_report_only_authorization", "pd_quotient_decision_exists_iff",
                     "collapse_pd_blocks_report_only_authorization"}
ROUTES = {
    "CMP-004": "The two authorization extensions over one XOR carrier use only its type. Choosing a validity bit and its interpretation needs further terms.",
    "CMP-008": "A report that mixes valid and invalid proposals can have only an unresolved verdict under two-sided soundness.",
    "CMP-012": "The terminal obstruction assumes NoTotalDecider relative to a supplied class and membership of the acceptance bit in that class.",
    "CMP-027": "With exact presence flags for both truth values, the engine can resolve every pure attained report. Computing those flags is owed.",
}


def inputs(root, graph, sources):
    guide = read_guide(graph, sources)
    card = next(n for n in guide["nodes"] if n["id"] == "DER-189")
    rev = graph["guide"]["repository_revision"]
    require(card["artifacts"]["lean_file"] == SOURCE and card["holds_on"] == ["S0_lean_core_host"], "DER-189")
    path = card["artifacts"]["receipt_json"]
    blob = archive(graph, rev, path)
    proof = json.loads(blob)
    require(proof["verified"] and proof["source"] == SOURCE and proof["theorems_checked"] == 52
            and proof["toolchain"] == "leanprover/lean4:v4.33.0" and set(proof["import_closure"]) == {IMPORT, PRIMITIVE}
            and proof["direct_imports"] == {IMPORT: proof["import_closure"][IMPORT]}, path)
    bound = {SOURCE: proof["source_sha256"], **proof["import_closure"]}
    by_path = {r["path"]:r for r in sources}
    for p, sha in bound.items():
        r = by_path[p]
        raw = Path(r["location"]).read_bytes()
        require(digest(raw) == sha == r["sha256"] and r["size_bytes"] == len(raw) and r["authority_effect"] == "None"
                and r["review_status"] == "reviewed_in_full" and r["line_count"] == len(raw.splitlines())
                and r["reviewed_ranges"] == [[1,r["line_count"]]], p)
    source = by_path[SOURCE]
    require(source["line_count"] == 790 and NOTE in source["review_notes"], SOURCE)
    lines = Path(source["location"]).read_text(encoding="utf-8-sig").splitlines()
    locations = {m[1]: i for i, line in enumerate(lines, 1) if (m := re.match(r"^theorem (\w+)", line))}
    deps = proof["dependencies"]
    require(len(locations) == 52 and locations.keys() == deps.keys() and QUOTIENT_THEOREMS <= deps.keys()
            and all(sorted(v) == (["Quot.sound","propext"] if k in QUOTIENT_THEOREMS else []) for k,v in deps.items()),
            "original declaration and axiom census")
    routes = {}
    for n in graph["nodes"]:
        key = n["id"]
        route = n.get("supplemental_evidence", {}).get("report_verdicts")
        if key not in ROUTES:
            require(route is None, key)
            continue
        expected = {"scope":ROUTES[key], "authority_effect":"None", "review_note":NOTE, "receipt":RECORD,
                    "source_refs":[source["id"]]}
        require(route == expected and source["id"] in n["source_refs"] and NOTE in n["review_notes"], key)
        routes[key] = expected
    require(routes.keys() == ROUTES.keys() and graph["report_verdicts"] == RECORD, RECORD)
    files = [NOTE, LEAN, RUST, "code/check_report_verdicts.py", "code/check_sorting_thresholds.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/check_lean_package.py",
             "code/external_imports.py", "code/guide_routes.py"]
    return {"guide_revision":rev, "guide_sha256":graph["guide"]["sha256"], "guide_node":card["id"],
            "terms": card["holds_on"], "source_id":source["id"], "source":SOURCE, "source_lines":[1,790],
            "direct_imports":proof["direct_imports"], "source_and_import_sha256":bound,
            "tfqm_revision":"fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d", "archived_receipt":path,
            "archived_receipt_sha256":digest(blob), "archived_compiler":proof["lean_version"],
            "original_theorems":{k:{"line":locations[k], "axioms":v} for k,v in deps.items()}, "routes":routes,
            "local_sha256":{p:digest((root/p).read_bytes()) for p in files}}


def replay(root, sources, refs):
    by_path = {r["path"]:r for r in sources}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work/"Computation").mkdir()
        for path in [PRIMITIVE, IMPORT, SOURCE]:
            source = work/path.removeprefix("lean4/")
            raw = Path(by_path[path]["location"]).read_bytes()
            require(digest(raw) == refs["source_and_import_sha256"][path], path)
            source.write_bytes(raw)
            subprocess.run(["lean","--root",tmp,"-o",str(source.with_suffix(".olean")),str(source)],
                           cwd=root.parents[1], env=dict(os.environ, LEAN_PATH=tmp), check=True)
        axioms = declarations(root, LEAN, THEOREMS, "ReportVerdicts", work)
    rust_controls(RUST, TESTS)
    return {"axioms":axioms, "rust_tests":TESTS, "lean":subprocess.check_output(["lean","--version"], cwd=root.parents[1], encoding="utf8").strip(),
            "rust":subprocess.check_output(["rustc","--version"], encoding="utf8").strip(),
            "lean_sha256":digest((root/LEAN).read_bytes()), "rust_sha256":digest((root/RUST).read_bytes()),
            "compiled_sources":refs["source_and_import_sha256"]}


def validate(root, graph, sources, receipt=None):
    if receipt is None:
        receipt = json.loads((root/RECORD).read_bytes())
    refs = inputs(root, graph, sources)
    require(receipt["authority_effect"] == "None" and receipt["inputs"] == refs, RECORD)
    native = receipt["native"]
    require(native["axioms"] == {"ComputationReview.ReportVerdicts."+n:["propext"] for n in THEOREMS}
            and native["rust_tests"] == TESTS and native["lean_sha256"] == refs["local_sha256"][LEAN]
            and native["rust_sha256"] == refs["local_sha256"][RUST] and native["lean"].startswith("Lean (version 4.33.0,")
            and native["rust"].startswith("rustc ") and native["compiled_sources"] == refs["source_and_import_sha256"],
            "local report verdict receipt")


if __name__ == "__main__":
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    rows = list(map(json.loads,(ROOT/graph["source_inventory"]).read_bytes().splitlines()))
    receipt = json.loads((ROOT/RECORD).read_bytes())
    validate(ROOT, graph, rows, receipt)
    require(replay(ROOT, rows, receipt["inputs"]) == receipt["native"], "native report verdict replay differs")
    print("Verified DER-189, five local Lean theorems and three Rust controls.")

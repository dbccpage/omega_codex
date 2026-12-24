"""Domain checks for report verdicts."""
from custody import digest
from custody import require
from pathlib import Path
from support.guide_routes import read_guide
from support.sorting_thresholds import archive
import json
import re


NOTE = "derivations/report_verdicts.md"


RECORD = "derivations/report_verdicts.json"


LEAN = "code/ReportVerdicts.lean"


RUST = "code/report_verdicts.rs"


SOURCE = "lean4/Computation/AuthorizationBoundary.lean"


IMPORT = "fm/lean/Studies/ZeroEquivalence.lean"


PRIMITIVE = "fm/lean/PrimitiveDifference.lean"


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

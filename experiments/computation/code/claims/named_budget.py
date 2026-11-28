"""Domain checks for named budget."""
from custody import digest as sha
from custody import require
from pathlib import Path
import io
import json
import re
import runpy
import subprocess
import tempfile
import zipfile


LEAN = "code/NamedBudget.lean"


RUST = "code/named_budget.rs"


CHECK = "code/check_named_budget.py"


NOTE = "derivations/named_budget.md"


VP = "experiments/anthropic_math_ideas/vp-vnp/"


WDE = "experiments/computation/witnessed_difference_erasure/"


CENSUS = "experiments/computation/from_u0_to_computation/"


NS = "ComputationReview.NamedBudget"


REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


THEOREMS = ["debit", "zero_iff", "exact_use_iff", "prefix_excluded", "incompatible_names",
            "two_one_bit_leaves", "frame_length", "unframe_frame", "build_balance",
            "framed_budget", "build_leaf_count", "tests_determine_counts"]


TESTS = ["tests::exact_use_matches_multiplicity", "tests::failed_debit_preserves_digits_and_topology",
         "tests::framed_names_recover_overlapping_raw_names"]


def checked(row):
    raw = Path(row["location"]).read_bytes()
    require(sha(raw) == row["sha256"], row["path"])
    return raw


def frozen_census_snapshot(snapshot, graph, pipeline):
    selectors = [
        graph["guide"]["path"],
        ":(glob)dag/derivations/29_computation/evidence/lean_receipts/*.json",
        ":(glob)dag/derivations/08_spine/obligation_derivations/evidence/*.json",
        ":(glob)dag/derivations/10_finite_qm_core/booked_phase_registered/*/evidence/lean.json",
        ":(glob)dag/derivations/10_finite_qm_core/cheap_phases/*/evidence/lean.json",
        ":(glob)lean4/Computation/*.lean",
    ]
    selectors.extend("/".join(parts) for parts in pipeline["OTHER_COMPUTATION_RECEIPT_RELPATHS"])
    archive = subprocess.check_output(["git", "-C", graph["source_root"], "archive", "--format=zip",
                                       graph["guide"]["repository_revision"], "--", *selectors])
    with zipfile.ZipFile(io.BytesIO(archive)) as entries:
        for member in entries.infolist():
            path = (snapshot/member.filename).resolve()
            require(path.is_relative_to(snapshot), member.filename)
            if not member.is_dir():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(entries.read(member))
    require(sha((snapshot/graph["guide"]["path"]).read_bytes()) == graph["guide"]["sha256"], "census guide")


def audit_records(rows, graph):
    census = rows[CENSUS + "evidence/dag_computation_census.json"]
    producer = rows[CENSUS + "code/dag_computation_census.py"]
    checked(producer)
    pipeline = runpy.run_path(producer["location"])
    with tempfile.TemporaryDirectory() as temp:
        snapshot = Path(temp).resolve()
        frozen_census_snapshot(snapshot, graph, pipeline)
        modules = archive_modules(rows, snapshot)
        require(pipeline["render_json"](pipeline["build_receipt"](snapshot)).encode() == checked(census),
                "full census reproduction on the frozen guide")
    ledger = checked(rows[WDE + "paper_claim_ledger.md"]).decode().splitlines()
    claims = [line.strip("| ").split(" | ") for line in ledger if line.startswith("| " + chr(96) + "WDE-")]
    require([c[0].strip(chr(96)) for c in claims] == [f"WDE-{n:02}" for n in range(1,43)]
            and all(len(c) == 7 and all(c) for c in claims), "erasure claim ledger")
    return {"modules": modules, "historical_guide_census_sha256": census["sha256"],
            "census_producer_sha256": producer["sha256"], "ledger_status": {c[0].strip(chr(96)):c[3] for c in claims}}


def archive_modules(rows, snapshot):
    audit = json.loads(checked(rows[WDE + "evidence/lean_axiom_audit.json"]))
    modules = {}
    for name, entry in audit["modules"].items():
        raw = (snapshot / entry["receipt"]).read_bytes()
        receipt = json.loads(raw)
        deps = receipt["dependencies"]
        public = entry["dependencies"]
        require(receipt["verified"] is True and receipt["toolchain"] == audit["toolchain"]
                and receipt["source"] == entry["source"]
                and receipt["source_sha256"] == entry["source_sha256"] == sha(checked(rows[entry["source"]])), name)
        require(all(set(deps[t]) == set(a) for t, a in public.items())
                and len(public) == entry["theorems_checked"] and len(deps) == entry["all_theorems_in_receipt"]
                and sum(not a for a in public.values()) == entry["zero_axiom_theorems"]
                and sum(not a for a in deps.values()) == entry["all_zero_axiom_in_receipt"]
                and not entry["disallowed_axioms"] and set(entry["observed_axioms"]) <= set(audit["allowed_axioms"]), name)
        modules[name] = {"receipt_sha256": sha(raw), "public": len(public), "all": len(deps),
                         "public_zero": sum(not a for a in public.values()), "all_zero": sum(not a for a in deps.values())}
    for column, total in [("public","total_public_theorems"), ("all","total_receipt_theorems_including_private"),
                          ("public_zero","total_zero_axiom_theorems"), ("all_zero","total_receipt_zero_axiom_including_private")]:
        require(sum(m[column] for m in modules.values()) == audit[total], total)
    require(len(modules) == audit["modules_checked"], "module count")
    return modules


def declarations(root, rows):
    local = (root / LEAN).read_text(encoding="utf8")
    result = {}
    for module, starts in {"Budget":["inductive Bt where","def decw :","def dec :","def decAll :","def zero :"],
                           "Postpone":["def val : List Bool","def ok (t : Bt)"]}.items():
        row = rows[VP + "NS1/" + module + ".lean"]
        src = "\n".join(checked(row).decode().splitlines())
        for start in starts:
            block = re.search(r"^" + re.escape(start) + r"[^\n]*(?:\n(?!\s*$)[^\n]+)*", src, re.M)
            require(block is not None and block[0] in local, start)
            result[start] = {"source":row["id"], "line":src[:block.start()].count("\n") + 1,
                             "declaration_sha256":sha(block[0].encode())}
    return result


def summary(root, graph, sources):
    rows = {s["path"]:s for s in sources}
    selected = {s["path"]:s for s in sources if NOTE in s["review_notes"]}
    require(len(selected) == 16, "named budget source coverage")
    package = [json.loads(l) for l in (root/"derivations/external_package_imports.jsonl").read_bytes().splitlines()]
    readings = {}
    for path, row in sorted(selected.items()):
        lines = checked(row).decode("utf-8-sig").splitlines()
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1,len(lines)]], path)
        readings[path] = {"source":row["id"], "sha256":row["sha256"], "lines":[1,len(lines)]}
        if path.startswith(VP):
            imports = next(p for p in package if p["source_id"] == row["id"])
            readings[path].update(imports=imports["imports"], in_solution_closure=imports["in_solution_closure"])
    refs = [n["id"] for n in graph["nodes"] if "named_budget" in n.get("supplemental_evidence",{})]
    require(set(refs) == {"CMP-005","CMP-008","CMP-011","CMP-013","CMP-016","CMP-017","CMP-018","CMP-019","CMP-028"}, refs)
    return {"authority_effect":"None", "external_revision":REV, "node_refs":refs,
            "readings":readings, "host_revision":graph["guide"]["repository_revision"],
            "source_declarations":declarations(root,rows),
            "license":{k:sha(checked(rows[VP+k])) for k in ["LICENSE","NOTICE"]},
            "archived_evidence":audit_records(rows, graph),
            "local_sha256":{p:sha((root/p).read_bytes()) for p in [LEAN,RUST,CHECK,NOTE]}}


def validate(root, graph, sources):
    result = json.loads((root / graph["named_budget_evidence"]).read_bytes())
    expected = summary(root, graph, sources)
    require({k:v for k,v in result.items() if k != "native"} == expected, "source and proof bindings")
    recorded = result["native"]
    require(list(recorded["axioms_by_declaration"]) == [NS+"."+n for n in THEOREMS]
            and recorded["rust_tests"] == TESTS and recorded["cases"] == 5456, "native receipt")
    return result

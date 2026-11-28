"""Audit the two U0 transition models and reconstruct the frozen fixture check."""
import argparse
from collections import Counter
import difflib
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import tempfile

from check_lean_package import ROOT, require
from check_reader_sources import source_bytes, version_bytes
from check_stack_projection import lean_dependencies, rust_controls
from check_stage_and_relabeling import PinnedFiles

PREFIX = "experiments/z_jhc/"
PKG = PREFIX + "pfp_classical_computation/"
NOTE = "derivations/transition_coverage.md"
RECORD = "derivations/transition_coverage.json"
LEAN = "code/TransitionCoverage.lean"
RUST = "code/transition_coverage.rs"
THEOREMS = ["exchange_involutive", "local_resets", "unique_reset_iff_coverage"]
TESTS = ["closed_pair_and_fixed_mixed_are_distinct_terms", "counts_by_orbits",
         "fourth_configuration_changes_uniqueness"]
REVALIDATION = PKG + "evidence/pr587_fixture_revalidation.json"
CASES = ["fx_cal01_valid", "fx_lean_prob_accepted", "fx_lean_sorry_rejected", "fx_wit_fugu_construction"]
FOCUS = [REVALIDATION, PKG + "evidence/replay_fixtures/fx_wit_fugu_construction/rendered_prompt.json",
         PKG + "lean4/WitnessedInternalTransition.lean", PKG + "lean4/WitnessedTransitionSupportBridge.lean",
         PKG + "pfp_cc/transition_verifier.py", PKG + "tests/test_pr587_review_regressions.py",
         PKG + "yaml/packets/witnessed_internal_transition.yaml"]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def compare_reader(reader, old, new, entries):
    pattern = re.compile(r"https://github\.com/dbccpage/omega_codex/blob/([a-f0-9]{40})/([^)]+)")
    pins = []
    old_lines = [line for line in old if line.strip()]
    new_lines = [line for line in new if line.strip() and not line.startswith("Source paths in this digest")]
    require(len(old_lines) == len(new_lines), reader)
    path_entries = {e["intake_path"]: e for e in entries if e["reader"] == reader}
    changes = []
    for left, right in zip(old_lines, new_lines):
        if right.startswith("- path: "):
            head, _, tail = right.partition(" pinned at ")
            require(left == head, right)
            path = head.removeprefix("- path: ").strip("`")
            entry = path_entries[path]
            if tail:
                match = pattern.search(tail)
                require(match is not None, tail)
                pins.append({"intake": path, "revision": match[1], "target": match[2],
                             "matches_corrected_source": (match[1],match[2]) ==
                               (entry["revision"],entry["canonical_path"])})
        elif left != right:
            if reader == "D":
                def pinned_link(match):
                    target = posixpath.normpath(posixpath.join(posixpath.dirname(entry["canonical_path"]), match[1]))
                    return f"](https://github.com/dbccpage/omega_codex/blob/{entry['revision']}/{target})"

                require(re.sub(r"\]\(([^)]+)\)", pinned_link, left) == right, "Reader D parent target")
            elif reader == "E":
                qualified = left.replace("boxed operational requirement", "bolded operational admission").replace(
                    "a stated minimality criterion,",
                    "a stated minimality criterion (finite deterministic extensions that retain `H` and preserve its exchange symmetry),")
                require(qualified == right, "Reader E transition statement")
            changes.append((left, right))
    return pins, changes


def source_review(root, graph, sources):
    rows = {r["path"]: r for r in sources if r["path"].startswith(PREFIX)}
    require(len(rows) == 406 and all(r["review_status"] == "reviewed_in_full" for r in rows.values()),
            "frozen z_jhc coverage")
    for path, row in rows.items():
        raw = source_bytes(row)
        if row["format"] == "utf8_text":
            count = len(raw.decode("utf-8-sig").splitlines())
            require(count == row["line_count"] and row["reviewed_ranges"] == ([[1,count]] if count else []),
                    path)
        else:
            require(row["format"] == "binary" and path.endswith(".pyc") and row["review_notes"], path)
    require(all(NOTE in rows[p]["review_notes"] for p in FOCUS), "seven final source reviews")
    supplement = json.loads((root/graph["source_snapshot_supplement"]).read_bytes())
    entries = json.loads((root/graph["reader_source_evidence"]).read_bytes())["entries"]
    versions = {}
    pins = []
    changes = {}
    for v in supplement["changed_versions"]:
        p = v["path"]
        if p not in rows:
            continue
        before = source_bytes(rows[p]).decode("utf-8-sig").splitlines()
        after = version_bytes(graph, v).decode("utf-8-sig").splitlines()
        require(v["review_status"] in {"reviewed_in_full", "same_text_after_newline_normalization"}
                and v["reviewed_ranges"] == [[1,len(after)]] and v["review_note"] == NOTE, p)
        ops = difflib.SequenceMatcher(None, before, after, autojunk=False).get_opcodes()
        versions[p] = {"old_sha256": v["original_sha256"], "sha256": v["sha256"], "git_blob": v["git_blob"],
                       "lines": len(after), "changed_new_lines": sum(n-m for tag,_,_,m,n in ops if tag!="equal"),
                       "assessment": v["review_assessment"]}
        if "/reader_" in p:
            reader = Path(p).stem[-1]
            refs, delta = compare_reader(reader,before,after,entries)
            pins.extend(refs)
            changes[reader] = len(delta)
    require(len(versions) == 26 and len(pins) == 273 and changes == {"A":0,"B":0,"C":0,"D":43,"E":1},
            "dated reader comparison")
    wrong = [pin for pin in pins if not pin["matches_corrected_source"]]
    require(len(wrong) == 1 and wrong[0]["intake"].endswith("dag_owe_05_occurrence_license/CLAIM_LEDGER.md"),
            "Reader E attribution")
    published = json.loads(source_bytes(rows[REVALIDATION]))
    tree = PinnedFiles(Path(graph["source_root"]), supplement["revision"])
    bindings = {}
    for path, sha in published["source_sha256"].items():
        require(digest(tree[path]) == sha, path)
        bindings[path] = {"checked_sha256": sha, "same_bytes_at_intake": rows[path]["sha256"] == sha}
    require(len(bindings) == 6 and sum(v["same_bytes_at_intake"] for v in bindings.values()) == 3,
            "fixture version comparison")
    prior = json.loads((root/graph["witnessed_latch_evidence"]).read_bytes())
    modules = {}
    for name in ["WitnessedInternalTransition","WitnessedTransitionSupportBridge"]:
        source = rows[PKG + "lean4/" + name + ".lean"]
        require(prior["modules"][name]["sha256"] == source["sha256"], name)
        modules[name] = {"id":source["id"], "sha256": source["sha256"],
                         "direct_imports": prior["modules"][name]["imports"],
                         "axioms_by_declaration": prior["theorem_axioms"][name]}
    routes = {n["id"]:n["supplemental_evidence"]["transition_coverage"] for n in graph["nodes"]
              if "transition_coverage" in n.get("supplemental_evidence",{})}
    require(set(routes) == {"CMP-003","CMP-004","CMP-005","CMP-007","CMP-009","CMP-022"}
            and all(r["receipt"] == RECORD and r["review_note"] == NOTE and r["authority_effect"] == "None"
                    for r in routes.values()),"transition coverage routes")
    return {"authority_effect":"None", "intake_files":len(rows), "formats":dict(Counter(r["format"] for r in rows.values())),
            "final_source_reviews":{p:{"id":rows[p]["id"], "sha256":rows[p]["sha256"]} for p in FOCUS},
            "supplement_revision":supplement["revision"], "version_reviews":versions,
            "published_reader_pins":len(pins), "remaining_misattribution":wrong,
            "changed_nonpath_reader_lines":changes, "fixture_revalidation_inputs":bindings,
            "source_lean": modules, "routes":routes,
            "local_sha256":{p:digest((root/p).read_bytes()) for p in [NOTE,LEAN,RUST,"code/check_transition_coverage.py"]}}


def replay_fixtures(graph, revision):
    repo = Path(graph["source_root"])
    tree = PinnedFiles(repo, revision)
    files = ["lean-toolchain", PKG + "tests/test_pr587_review_regressions.py"]
    pyfiles = ["__init__", "canonical", "immune", "operad_runner", "oracles", "prompt_family", "transition_verifier"]
    files.extend(PKG + "pfp_cc/" + name + ".py" for name in pyfiles)
    files.extend(p for p in tree.tree if p.startswith((PKG + "yaml/packets/", PKG + "evidence/replay_fixtures/")))
    tree.fetch(files)
    with tempfile.TemporaryDirectory(prefix="omega-transition-review-") as temp:
        dest = Path(temp)
        for path in files:
            target = dest/path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(tree[path])
        package = dest/PKG
        program = (
            "import json\nfrom pathlib import Path\nfrom pfp_cc.prompt_family import revalidate_run_directory\n"
            "bundles=sorted(Path('evidence/replay_fixtures').glob('*/replay_manifest.json'))\n"
            "print(json.dumps([revalidate_run_directory(f.parent) for f in bundles]))"
        )
        env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
        reports = json.loads(subprocess.check_output([sys.executable,"-B","-c",program],cwd=package,env=env))
        original = json.loads(tree[REVALIDATION])
        require([r["run_name"] for r in reports] == CASES and reports == original["results"],
                "fresh offline fixture verdicts differ from published records")
        check = subprocess.run([sys.executable,"-B","-m","unittest","discover","-s","tests",
                                "-p","test_pr587_review_regressions.py","-v"],cwd=package,env=env,
                               capture_output=True,text=True,check=True)
        require("Ran 3 tests" in check.stderr and check.stderr.rstrip().endswith("OK"), check.stderr)
        return {"fixture_reports":reports, "regression_tests":re.findall(r"^(test_\w+) \(",check.stderr,re.M),
                "source_tree":revision}


def validate(root, graph, sources):
    rec = json.loads((root/RECORD).read_bytes())
    require(graph["transition_coverage"] == RECORD and rec["inputs"] == source_review(root,graph,sources),
            "transition coverage receipt")
    require(list(rec["native"]["lean_axioms"]) == ["TransitionCoverage."+n for n in THEOREMS]
            and rec["native"]["rust_tests"] == TESTS and len(rec["offline"]["regression_tests"]) == 3,
            "transition replay coverage")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    inputs = source_review(ROOT,graph,sources)
    host = ROOT.parents[1]
    version = subprocess.check_output(["lean","--version"],cwd=host,encoding="utf8").strip()
    require((host/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.0" and "4.33.0" in version,
            "Lean toolchain")
    deps = lean_dependencies(LEAN,"TransitionCoverage",THEOREMS,host)
    rust_controls(RUST,TESTS)
    native = {"imports":["Lean Init","Rust std"], "lean_version":version, "lean_axioms":deps,
              "rust_version":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),"rust_tests":TESTS}
    out = {"inputs":inputs,"native":native,"offline":replay_fixtures(graph,inputs["supplement_revision"])}
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
    else:
        require(out == json.loads((ROOT/RECORD).read_bytes()), "transition coverage replay differs")
    print("Reviewed 406 files and 26 dated versions. Verified 3 Lean declarations, 3 Rust tests, "
          "4 fixture revalidations and 3 archived regression tests.")


if __name__ == "__main__":
    main()

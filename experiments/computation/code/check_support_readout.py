"""Reproduce the support bound and the four archived corpus-citation answers offline."""
import argparse
import json
import subprocess
from pathlib import Path

from check_stack_projection import lean_dependencies, rust_controls
from review_classical_campaign import ROOT, PREFIX, canonical, digest, require, swap_result

LEAN = "code/SupportReadout.lean"
RUST = "code/support_readout.rs"
RECORD = "derivations/support_readout_evidence.json"
NOTE = "derivations/support_readout.md"
NAMES = ["interior_support", "endpoint_lower_bound", "midpoint_covers",
         "support_estimator_optimal", "all_allocations_optimal", "quarter_gap_no_decision"]
TESTS = ["minimax_over_all_interior_tickets", "thresholds_separate_equal_support"]


def finite_answers():
    partner = {0: 1, 1: 0, 2: 3, 3: 2}
    seen = set()
    current = 0
    while current in partner and current not in seen:
        seen.add(current)
        current = partner[current]
    # The tropical zero is infinity. A finite operand makes the minimum finite.
    # In the cyclotomic ring the nonzero constants +1 and -1 cancel.
    return {"orbit_from_0_covers_fin5": seen == set(range(5)),
            "moves_1_0_2_endpoint": swap_result("11220", [1, 0, 2]),
            "moves_1_2_0_endpoint": swap_result("11220", [1, 2, 0]),
            "tropical_min_classical": True, "z8_classical": False}


def source_review(sources):
    rows = {r["path"][len(PREFIX):]: r for r in sources if r["path"].startswith(PREFIX)}
    bindings = {}

    def read(rel):
        row = rows[rel]
        data = Path(row["location"]).read_bytes()
        require(digest(data) == "sha256:" + row["sha256"], rel)
        bindings[rel] = {"source_id": row["id"], "sha256": row["sha256"]}
        return data

    def obj(rel):
        return json.loads(read(rel))

    challenge = obj("runs/w3_openai_astra62_challenge/raw_output.txt")
    split = challenge["probabilistic_vs_boolean_vs_quantum_split"]
    require("(1/4,3/4)" in split and "(3/4,1/4)" in split, "quarter-gap source")
    oracle = read("pfp_cc/oracles.py").decode()
    require('if reply.get("four_slot_contradiction_found") is not False:' in oracle, "historical challenge gate")
    kernel = read("lean4/ClassicalComputationDefinitive.lean").decode()
    answers = finite_answers()
    cases = {}
    for suffix in ("novs_oai_4omini", "novs_oai_sol62", "withvs_oai_4omini", "withvs_oai_sol62"):
        stem = "runs/w4_vs01_" + suffix + "/"
        reply = obj(stem + "raw_output.txt")
        prompt = obj(stem + "rendered_prompt.json")
        host = obj(stem + "host_receipt.json")
        meta = obj(stem + "provider_meta.json")
        manifest = obj(stem + "replay_manifest.json")
        require(prompt["task_id"] == reply["task_id"] == host["task_id"] == manifest["task_id"]
                and host["authority_effect"] == reply["authority_effect"] == "None"
                and digest(canonical(host)) == manifest["receipt_digest"]
                and host["accepted"] is manifest["host_accepted"], stem)
        finite = reply["exact_finite_checks"]
        require(finite.keys() == answers.keys(), stem)
        matches = [k for k, v in answers.items() if canonical(finite[k]) == canonical(v)]
        calls = meta["file_search_citations"] or []
        require(len(calls) == meta["file_search_call_count"] and
                bool(prompt["vector_store_ids"]) == bool(calls), stem)
        if suffix == "withvs_oai_sol62":
            require(all(cit["file_basename"] == "ClassicalComputationDefinitive.lean"
                        and any(f"{kind} {cit['declaration_name']} " in kernel
                                for kind in ("structure", "def", "theorem")) for cit in reply["citations"]),
                    "accepted declaration citations")
        cases[suffix] = {"finite_fields_correct": matches, "host_accepted": host["accepted"],
                         "citations_supplied": len(reply["citations"]), "search_calls": len(calls),
                         "search_hits_with_repetition": sum(len(call["results"]) for call in calls)}
    require([(len(v["finite_fields_correct"]), v["host_accepted"]) for v in cases.values()]
            == [(2, False), (5, False), (2, False), (5, True)], "verdict collision")
    labels = {}
    for name in sorted(k for k in rows if "/rendered_prompt.json" in k and "/w2_" in k
                       and "h1_semiring_mixed_three" in k):
        prompt = obj(name)
        contains = "Bool OR, Nat +, and tropical min pass while Int +, F2 xor, and Z[i] fail" in " ".join(
            prompt["system_prompt"].split())
        require(contains == (prompt["generation_id"] == 2), name)
        labels[prompt["run_name"]] = contains
    require(len(labels) == 4, "H1 prompt coverage")
    fixtures = {}
    for name in ("fx_cal01_valid", "fx_lean_prob_accepted", "fx_lean_sorry_rejected"):
        stem = "evidence/replay_fixtures/" + name + "/"
        meta, host, manifest = (obj(stem + f) for f in ("provider_meta.json", "host_receipt.json", "replay_manifest.json"))
        prompt = read(stem + "rendered_prompt.json")
        raw = read(stem + "raw_output.txt")
        reply = json.loads(raw)
        require(meta["model_returned"] == "stub-offline" and meta["run_name"] == name == manifest["run_name"]
                and json.loads(prompt)["run_name"] == name and digest(prompt) == manifest["prompt_sha256"]
                and digest(raw) == manifest["raw_reply_sha256"] and digest(canonical(host)) == manifest["receipt_digest"]
                and manifest["host_accepted"] is host["accepted"] and host["authority_effect"] == "None", stem)
        if name.startswith("fx_lean"):
            sub = obj(stem + "lean_receipt.json")
            code = read(stem + "Candidate.lean").decode().replace("\r\n", "\n")
            require(reply["lean_code"] == code and digest(code.encode()) == sub["code_sha256"]
                    and sub["accepted"] is host["accepted"], stem)
            if "sorry" in name:
                require(not sub["accepted"] and "sorry" in code and "sorry" in str(sub["errors"]), stem)
            else:
                require(sub["accepted"] and not sub["missing_expected_theorems"]
                        and list(sub["axioms_reported"].values()) == [[]] * 5, stem)
        fixtures[name] = host["accepted"]
    return {"source_bindings": bindings, "finite_answers": answers, "citation_task": cases,
            "class_labels_in_rendered_H1_system_prompt": labels, "offline_fixtures": fixtures}


def replay(graph, rows):
    result = source_review(rows)
    host = ROOT.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean pin")
    version = subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip()
    require("version 4.33.0," in version, version)
    deps = lean_dependencies(LEAN, "ComputationReview.SupportReadout", NAMES, host)
    rust_controls(RUST, TESTS)
    files = [LEAN, RUST, "code/check_support_readout.py", "code/check_stack_projection.py",
             "code/review_classical_campaign.py", "code/check_lean_package.py"]
    return {**result, "authority_effect": "None", "revision": graph["guide"]["repository_revision"],
            "lean_version": version, "lean_dependencies": deps, "rust_tests": TESTS,
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "local_sha256": {f: digest((ROOT / f).read_bytes()) for f in files}}


def validate(root, graph, rows):
    require(graph["support_readout_evidence"] == RECORD, "support evidence path")
    record = json.loads((root / RECORD).read_bytes())
    require(all(record[k] == v for k, v in source_review(rows).items())
            and record["authority_effect"] == "None" and record["revision"] == graph["guide"]["repository_revision"]
            and all(digest((root / k).read_bytes()) == v for k, v in record["local_sha256"].items())
            and set(record["lean_dependencies"]) == {"ComputationReview.SupportReadout." + n for n in NAMES}
            and record["rust_tests"] == TESTS, "support evidence mismatch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    result = replay(graph, rows)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(result == json.loads((ROOT / RECORD).read_bytes()), "replay differs")
    print("Six support theorems, two Rust controls, four citation trials, four H1 prompts and three offline fixtures.")

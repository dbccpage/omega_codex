"""Retain exact-source state admission, trace-distance and bypass evidence."""
import hashlib
import json
import sys
from pathlib import Path

CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-88078c-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-88078c-python-001","binding":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-88078c-binding-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-mutations-88078c-001","journal":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-mutations-88078c-001/journal.json","native_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-88078c-driver.py","binding_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-88078c-driver.py","native_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-native-mutation-88078c.py","discovery":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-refusal-discovery-f38234-001","discovery_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-refusal-discovery-f38234.py"}''')
SOURCE, TREE = "88078c00be1efaf92d34c6cb1767dd1d02d311eb", "ff4f5217dd23c69bcbd820f25f5672b5611f11c9"
ROOT, DEST = Path.cwd().resolve(), Path(sys.argv[1]).resolve()
if DEST.exists() or DEST != ROOT / "omega_engine_operations/evidence/omega_campaign/state_trace_distance_native_001":
    raise SystemExit("NEW_SCOPED_CAPSULE_REQUIRED")
prepared, runs = {}, []


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def copy(path, relative):
    name = Path(relative).as_posix()
    assert name not in prepared and (DEST / name).resolve().is_relative_to(DEST)
    prepared[name] = Path(path).read_bytes()


def retain(directory, prefix, driver=None):
    directory = Path(directory)
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE
    assert receipt["authority_effect"] == "None"
    if driver:
        assert receipt["runner_sha256"] == sha(Path(CONFIG[driver]).read_bytes())
    runs.append({"path": prefix, "source_commit": SOURCE, "source_tree": TREE,
                 "driver": driver + ".py" if driver else None, "status": receipt["status"]})
    copy(directory / "receipt.json", prefix + "/receipt.json")
    for command in receipt["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            name = command["name"] + "." + stream + ".log"
            assert sha((directory / name).read_bytes()) == command[stream + "_sha256"]
            copy(directory / name, prefix + "/" + name)
    for name in ("pytest.junit.xml", "pytest.session.json"):
        if (directory / name).is_file():
            copy(directory / name, prefix + "/" + name)


native = read(Path(CONFIG["native"]) / "receipt.json")
assert native["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert sum(p["executed"] for p in native["populations"]) == 344
assert sum(p["passed"] for p in native["populations"]) == 343
assert [n for p in native["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
retain(CONFIG["native"], "native", "native_driver")
python = read(Path(CONFIG["python"]) / "receipt.json")
assert python["status"] == "PASS" and python["pytest"]["counts"]["executed"] == 83
retain(CONFIG["python"], "python")
retain(CONFIG["binding"], "binding", "binding_driver")
for driver in ("native_driver", "binding_driver", "native_mutation_driver"):
    copy(CONFIG[driver], driver + ".py")

binding = Path(CONFIG["binding"])
audit, inventory = read(binding / "audit/receipt.json"), read(binding / "audit/inventory.json")
outcome = read(binding / "audit/native.stdout.log")
assert audit["status"] == "STATIC_INCOMPLETE"
assert outcome["audit"]["supplied_sources"] == 1423 and outcome["audit"]["supplied_bindings"] == 29
assert audit["finding_counts"]["UNBOUND_SOURCE"] == 1394
owned = {row[k] for row in outcome["audit"]["checked_bindings"] for k in ("document", "source")}
assert not [f for f in outcome["audit"]["findings"] if f["path"] in owned]
for stream in ("stdout", "stderr"):
    assert sha((binding / ("audit/native." + stream + ".log")).read_bytes()) == audit[stream + "_sha256"]
for name in ("receipt.json", "inventory.json", "native.stdout.log", "native.stderr.log"):
    copy(binding / "audit" / name, "binding/audit/" + name)
excluded_raw = (binding / "audit/native.stdin.json").read_bytes()
assert sha(excluded_raw) == audit["input_sha256"] == inventory["input_sha256"]
excluded = [{"path": "binding/audit/native.stdin.json", "bytes": len(excluded_raw), "sha256": sha(excluded_raw),
             "disposition": "RECONSTRUCT_FROM_PINNED_GIT_OBJECTS_AND_RETAINED_INVENTORY"}]

journal = read(Path(CONFIG["journal"]))
assert journal["status"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
assert len(journal["cases"]) == 31
assert len({case["name"] for case in journal["cases"]}) == 31
assert len(journal["setup_failures"]) == 1
assert journal["setup_failures"][0]["test_credit"] == journal["setup_failures"][0]["kill_credit"] == 0
assert len(journal["restoration_failures"]) == 1
assert journal["restoration_failures"][0]["restored_clean"] is True
assert journal["restoration_failures"][0]["restored_sha256"] == journal["original_sha256"]
assert journal["restoration_failures"][0]["test_credit"] == journal["restoration_failures"][0]["kill_credit"] == 0
mutations = Path(CONFIG["mutations"])
for case in journal["cases"]:
    assert case["restored_clean"] and case["restored_sha256"] == journal["original_sha256"]
    assert case["receipt_status"] == "EXPECTED_BYPASS_REJECTED" and case["producer_exit_code"] == 0
    receipt = read(mutations / case["name"] / "receipt.json")
    assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
    assert receipt["populations"][0]["executed"] == receipt["populations"][0]["failed"] == 1
    retain(mutations / case["name"], "mutations/" + case["name"], "native_mutation_driver")
for case in ("baseline", "restored"):
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == ("UNMODIFIED_BASELINE_PASSED" if case == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    assert receipt["populations"][0]["passed"] == receipt["populations"][0]["executed"] == 283
    retain(mutations / case, "mutations/" + case, "native_mutation_driver")
copy(CONFIG["journal"], "mutations/journal.json")
# Discovery is an exploratory dirty-source run, never final acceptance.
discovery = Path(CONFIG["discovery"])
probe = read(discovery / "receipt.json")
assert probe["source_commit"] == "f38234d96f8d85bb68b1e04c6a8e020525810e08"
assert probe["acceptance_credit"] is False and probe["authority_effect"] == "None"
copy(CONFIG["discovery_driver"], "discovery/driver.py")
copy(discovery / "receipt.json", "discovery/receipt.json")
for command in probe["commands"]:
    assert command["failure"] is None and command["exit_code"] == 0
    for stream in ("stdout", "stderr"):
        name = command["name"] + "." + stream + ".log"
        assert sha((discovery / name).read_bytes()) == command[stream + "_sha256"]
        copy(discovery / name, "discovery/" + name)
patch = json.loads(r'''{"source_commit":"f38234d96f8d85bb68b1e04c6a8e020525810e08","path":"omega_engine/crates_rs/omega_functional/src/distinguishability.rs","anchor":"    fn c(re: f64, im: f64) -> Complex64 {\n        Complex64::new(re, im)\n    }\n","addition":"\n    #[test]\n    fn campaign_difference_refusal_discovery() {\n        let mut observations = 0usize;\n        for budget in 1..=8 {\n            let policy = DistinguishabilityPolicy::new(\n                SpectrumPolicy::new(4, budget, f64::EPSILON, 1e-12).unwrap(), 1e-10\n            ).unwrap();\n            let owner = DistinguishabilityFunctional::new(policy);\n            let candidates = [\n                vec![1.0, 0.0, 0.0, 0.0],\n                vec![0.0, 1.0, 0.0, 0.0],\n                vec![0.5, 0.5, 0.5, 0.5],\n                vec![0.5, -0.5, 0.5, 0.5],\n                vec![0.6, 0.8, 0.0, 0.0],\n                vec![0.6, 0.0, 0.8, 0.0],\n            ];\n            for (li,l) in candidates.iter().enumerate() {\n                for (ri,r) in candidates.iter().enumerate() {\n                    let make = |v: &Vec<f64>| DVector::from_iterator(4, v.iter().map(|x| c(*x,0.0)));\n                    if let (Ok(left),Ok(right)) = (owner.admit_pure_vector(&make(l)),owner.admit_pure_vector(&make(r))) {\n                        if let Err(error) = owner.trace_distance(&left,&right) {\n                            println!(\"DISCOVERY budget={budget} left={li} right={ri} error={error:?}\");\n                            observations += 1;\n                        }\n                    }\n                }\n            }\n        }\n        println!(\"DISCOVERY observations={observations}; this is not an acceptance test\");\n        println!(\"TRACE {:?}\", owner().admit_matrix(&diagonal(&[f64::MAX/2.0;4])));\n    }\n"}''')
import subprocess
original = subprocess.check_output(["git", "cat-file", "blob", patch["source_commit"] + ":" + patch["path"]], cwd=ROOT)
assert original.count(patch["anchor"].encode()) == 1
actual_probe = original.replace(patch["anchor"].encode(), (patch["anchor"] + patch["addition"]).encode())
assert sha(actual_probe) == probe["dirty_probe_sha256"]
prepared["discovery/source_patch.json"] = (json.dumps(patch, indent=2, sort_keys=True) + "\n").encode()
copy(Path(__file__), "publish_receipts.py")
prepared["report.md"] = "# Bounded state admission and trace-distance checkpoint\n\nAuthorityEffect: None. Windows-only and offline.\n\nTested source: 88078c00be1efaf92d34c6cb1767dd1d02d311eb.\nTree: ff4f5217dd23c69bcbd820f25f5672b5611f11c9.\nThe earlier f38234d checkpoint is not relabelled as this source. The follow-up\nadds direct witnesses for trace overflow and the separate difference budget.\n\nThe complete owning-package run executed 344 cases: 343 passed. The remaining\ntransport-amplitude declaration fails the sole registry gate. All 283 library\ntests, 18 documentation witnesses, 83 Python cases and all-target Clippy passed.\nThe 21 new unit witnesses and three compile-fail deserialization witnesses\nare included in these populations, not additional unique tests.\n\nThirty-one isolated native bypasses each failed one completed named test.\nThe unmodified baseline and byte-identical restoration passed 283 library\ncases. Every producer command, binary digest, anchor and restored source digest\nis retained. One patch-formatting mistake was refused by exact-byte preflight\nbefore Cargo; it receives no test or mutation-kill credit. The corrected\nline-preserving patch runner did not weaken that refusal. A later ambiguous\nreverse patch was caught by the restoration digest; unique surrounding context\nrestored the original bytes before any further test. That incident grants no\nextra test or kill credit and is retained in the restoration-failure journal.\n\nSeven rational fixtures are checked independently with exact diagonal arithmetic\nand complex 2x2 characteristic polynomials. Numerical admission checks the\noriginal finite Hermitian representation, observed unit-trace/unit-norm slack,\nand every computed eigenvalue. Retained negative slack is not repaired.\nBoth selected policies and dimensions must match before subtraction. The\nresult retains both original inputs, their spectral evidence, the complete\ndifference, and every half-absolute eigenvalue, including zeros. Approximate\nnear-density input can yield distance above one; no probability clamp is used.\n\nThe bounded discovery run is retained separately, labelled as exploratory\ndirty-source work with zero acceptance credit. It found inputs admitted within\ntwo solver iterations whose difference needs more work; the pinned production\ntest now proves a typed DIFFERENCE budget refusal and independent sqrt(3/4)\npositive expectation with sufficient budget. A separate finite diagonal input\nproves TRACE_ARITHMETIC instead of misclassifying overflow as trace mismatch.\n\nDistanceArithmetic remains a defensive guard without a decisive public-input\nwitness in this tranche. No mutation kill or complete refusal coverage is\nclaimed for it. An isolated arithmetic witness or a checked boundedness argument\nremains an explicit coverage obligation; this is not an exact rounding enclosure\nor general proof of the external eigensolver.\n\nThe declaration preserves its historical identity and ShapeOnly ceiling.\nOnly the two real spectral dependency URNs are added to governance and its\ngenerated projection. The original document digest is separately retained;\nthe amended document is not described as byte-identical. Projection custody\nis 78 reviewed and 253 unreconciled inputs out of 331.\n\nThe complete-input audit supplies 1,423 Rust sources and 29 reviewed bindings,\nwith no findings on those pairs and 1,394 unbound sources. STATIC_INCOMPLETE\nremains the correct overall status. The large input is digest-bound and\nreconstructible from pinned Git objects, not duplicated here.\n\nLegacy general-matrix path/Schatten APIs remain unchanged and explicitly\nunmigrated. Xi's unchecked inputs, transport, functional-boundary corpus,\nmeasurement promotion, actor/council enforcement, native acceptance workloads,\nand the rest of M1-M5 remain open. No exact PSD, physical-state, primary-score,\nworkload, arbitrary-code-sandbox, Linux or live-provider authority is granted.\n".encode()

index = {"schema": "omega.state-trace-distance-native.custody.v1", "authority_effect": "None",
         "sources": [{"commit": SOURCE, "tree": TREE}], "runs": runs, "excluded_inputs": excluded,
         "files": [{"path": k, "bytes": len(v), "sha256": sha(v)} for k, v in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for name, raw in prepared.items():
    destination = DEST / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values()))}))

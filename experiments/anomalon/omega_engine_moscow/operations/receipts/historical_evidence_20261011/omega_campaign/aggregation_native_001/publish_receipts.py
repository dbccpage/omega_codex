"""Retain exact-source graph aggregation and checkout bypass evidence."""
import hashlib
import json
import sys
from pathlib import Path

CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/aggregation-48211c-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/aggregation-48211c-python-001","binding":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-48211c-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/aggregation-mutations-48211c-001","journal":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/aggregation-mutation-journal-48211c.json","native_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/aggregation-48211c-driver.py","binding_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-48211c-driver.py","native_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/aggregation-native-mutation-48211c.py","checkout":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/checkout-48211c-001","checkout_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/checkout-48211c-driver.py"}''')
SOURCE, TREE = "48211c66f0006f268adada079db0af7133b7b89e", "c1ec3fa0cb7f1529a78924bd1bbebf060e76de6a"
ROOT, DEST = Path.cwd().resolve(), Path(sys.argv[1]).resolve()
if DEST.exists() or DEST != ROOT / "omega_engine_operations/evidence/omega_campaign/aggregation_native_001":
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
assert sum(p["executed"] for p in native["populations"]) == 303
assert sum(p["passed"] for p in native["populations"]) == 302
assert [n for p in native["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
retain(CONFIG["native"], "native", "native_driver")
python = read(Path(CONFIG["python"]) / "receipt.json")
assert python["status"] == "PASS" and python["pytest"]["counts"]["executed"] == 15
retain(CONFIG["python"], "python")
retain(CONFIG["binding"], "binding", "binding_driver")
for driver in ("native_driver", "binding_driver", "native_mutation_driver", "checkout_driver"):
    copy(CONFIG[driver], driver + ".py")

binding = Path(CONFIG["binding"])
audit, inventory = read(binding / "audit/receipt.json"), read(binding / "audit/inventory.json")
outcome = read(binding / "audit/native.stdout.log")
assert audit["status"] == "STATIC_INCOMPLETE"
assert outcome["audit"]["supplied_sources"] == 1421 and outcome["audit"]["supplied_bindings"] == 27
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
assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
assert journal["native_killed"] == len(journal["cases"]) == 18 and journal["checkout_killed"] == 1
assert journal["survived"] == [] and set(journal["completed"]) == set(journal["cases"])
mutations = Path(CONFIG["mutations"])
for case in journal["cases"]:
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
    assert receipt["populations"][0]["executed"] == receipt["populations"][0]["failed"] == 1
    retain(mutations / case, "mutations/" + case, "native_mutation_driver")
for case in ("baseline", "restored"):
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == ("UNMODIFIED_BASELINE_PASSED" if case == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    assert receipt["populations"][0]["passed"] == receipt["populations"][0]["executed"] == 247
    retain(mutations / case, "mutations/" + case, "native_mutation_driver")
checkout = Path(CONFIG["checkout"])
for case in ("baseline", "mutation", "restored"):
    receipt = read(checkout / case / "receipt.json")
    assert receipt["verified_files"] == len(receipt["files"]) == 10
    expected = {"baseline": "UNMODIFIED_BASELINE_PASSED", "mutation": "EXPECTED_BYPASS_REJECTED",
                "restored": "BYTE_IDENTICAL_RESTORATION_PASSED"}[case]
    assert receipt["status"] == expected
    mismatches = [f["path"] for f in receipt["files"] if not f["equal"]]
    assert mismatches == (["omega_engine/crates_rs/omega_functional/src/aggregation.rs"] if case == "mutation" else [])
    assert receipt["refusal"] == ("CHECKOUT_BYTES_CHANGED" if case == "mutation" else None)
    retain(checkout / case, "checkout/" + case, "checkout_driver")
copy(CONFIG["journal"], "mutations/journal.json")
copy(Path(__file__), "publish_receipts.py")
prepared["report.md"] = "# Exact finite graph aggregation checkpoint\n\nAuthorityEffect: None. Windows-only and offline.\n\nSource: 48211c66f0006f268adada079db0af7133b7b89e; tree c1ec3fa0cb7f1529a78924bd1bbebf060e76de6a.\n\nThe owning-package run executed 303 cases: 302 passed; the four-declaration\nregistry gap remains the sole failure. All 247 library tests, 13 documentation\nwitnesses, 15 focused Python cases and all-target Clippy passed.\n\nEighteen native production-anchor bypasses failed completed named tests.\nThe restored source passed all 247 library tests. Setup errors and skips\nreceive no credit. A separate checkout-byte-policy experiment exports ten\nhash-bound files with autocrlf=true and eol=crlf: all are byte-identical.\nRemoving only aggregation.rs's LF rule causes CHECKOUT_BYTES_CHANGED for that\nfile, then byte-identical attribute restoration passes all ten exports.\nThis export probe is not native compilation or whole-repository byte coverage.\n\nAggregation retains the actual fine multigraph, dense onto partition, exact\naverages, every fine and coarse edge contribution, source-edge references and\ncollapsed edges. It never invents a chain. A retained exact counterexample\nincreases defect from zero to five: no universal monotonicity theorem follows.\nGrid boundary, shape and block size remain bound even to empty evidence.\nThe quotient preserves multigraph multiplicity and is not legacy simple-grid\nparity. These diagnostics are not primary scores, ranking or workload verdicts.\n\nThe complete-input binding audit covers 1,421 Rust files: 27 reviewed pairs\nand 1,394 unbound sources. No finding targets a reviewed pair; the overall\naudit remains STATIC_INCOMPLETE. The large input is digest-bound and\nreconstructible, not duplicated.\n\nFour native declarations, 254 unreconciled projections, legacy consumers,\nmeasurement promotion defects and the full M1-M5 implementation remain open.\nNeither this checkpoint nor the restored historical ShapeOnly declaration\ngrants operational completeness, actor licensing, carrier authentication,\narbitrary-code sandboxing, Linux or live-service verification.\n".encode()
index = {"schema": "omega.graph-aggregation-native.custody.v1", "authority_effect": "None",
         "sources": [{"commit": SOURCE, "tree": TREE}], "runs": runs, "excluded_inputs": excluded,
         "files": [{"path": k, "bytes": len(v), "sha256": sha(v)} for k, v in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for name, raw in prepared.items():
    destination = DEST / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values()))}))

"""Retain exact-source functional dispatcher and checker bypass evidence."""
import hashlib
import json
import sys
from pathlib import Path

CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/factory-5dacbb-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/factory-5dacbb-python-001","binding":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-5dacbb-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/factory-mutations-5dacbb-001","journal":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/factory-mutation-journal-5dacbb.json","native_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/factory-5dacbb-driver.py","binding_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-5dacbb-driver.py","native_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/factory-native-mutation-5dacbb.py","python_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/factory-python-mutation-5dacbb.py"}''')
SOURCE, TREE = "5dacbb3a20dd21fe6a18e6f2cf70c5e4167cbabf", "6908ac9dd95bf08bb2b4f3de6e308a380e08ae4f"
ROOT, DEST = Path.cwd().resolve(), Path(sys.argv[1]).resolve()
if DEST.exists() or DEST != ROOT / "omega_engine_operations/evidence/omega_campaign/functional_factory_001":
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
assert sum(p["executed"] for p in native["populations"]) == 289
assert sum(p["passed"] for p in native["populations"]) == 288
assert [n for p in native["populations"] for n in p["failing_tests"]] == ["every_canonical_omega_functional_contract_is_registered"]
retain(CONFIG["native"], "native", "native_driver")
python = read(Path(CONFIG["python"]) / "receipt.json")
assert python["status"] == "PASS" and python["pytest"]["counts"]["executed"] == 14
retain(CONFIG["python"], "python")
retain(CONFIG["binding"], "binding", "binding_driver")
for driver in ("native_driver", "binding_driver", "native_mutation_driver", "python_mutation_driver"):
    copy(CONFIG[driver], driver + ".py")

binding = Path(CONFIG["binding"])
audit, inventory = read(binding / "audit/receipt.json"), read(binding / "audit/inventory.json")
outcome = read(binding / "audit/native.stdout.log")
assert audit["status"] == "STATIC_INCOMPLETE"
assert outcome["audit"]["supplied_sources"] == 1420 and outcome["audit"]["supplied_bindings"] == 26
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
assert journal["native_killed"] == len(journal["cases"]) == 16 and journal["python_killed"] == 1
assert journal["survived"] == [] and set(journal["completed"]) == set(journal["cases"])
mutations = Path(CONFIG["mutations"])
for case in [*journal["cases"], "python-stale-check"]:
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
    assert receipt["populations"][0]["executed"] == receipt["populations"][0]["failed"] == 1
    driver = "python_mutation_driver" if case == "python-stale-check" else "native_mutation_driver"
    retain(mutations / case, "mutations/" + case, driver)
for case, count, driver in (("baseline", 235, "native_mutation_driver"), ("restored", 235, "native_mutation_driver"), ("python-restored", 5, "python_mutation_driver")):
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == ("UNMODIFIED_BASELINE_PASSED" if case == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    assert receipt["populations"][0]["passed"] == receipt["populations"][0]["executed"] == count
    retain(mutations / case, "mutations/" + case, driver)
copy(CONFIG["journal"], "mutations/journal.json")
copy(Path(__file__), "publish_receipts.py")
prepared["report.md"] = (
    "# Checked functional dispatcher checkpoint\n\n"
    "AuthorityEffect: None. Windows-only and offline.\n\n"
    f"Source: {SOURCE}; tree {TREE}.\n\n"
    "The complete owning-package run executed 289 cases: 288 passed; the five-declaration "
    "registry gap remains the sole failure. All 235 library tests, 11 documentation "
    "witnesses, 14 focused Python cases and all-target Clippy passed.\n\n"
    "Sixteen native production-anchor bypasses and one stale-vector-checker bypass "
    "failed completed named tests. Restored source bytes passed 235 library tests "
    "and five generator/migration tests. Setup errors and skips receive no credit.\n\n"
    "The dispatcher supports explicitly configured exact Phi1 and Gamma2 only. "
    "Independent Python arithmetic and encoding vectors check every record field. "
    "Replay recomputes against the original typed input and configuration; an "
    "attacker-rehashed false claim is insufficient. There is no authority promotion, "
    "workload verdict, fallback, raw-Phi1 substitute or Xi/Wigner-Yanase alias.\n\n"
    "The binding audit covers 1,420 Rust files: 26 reviewed pairs and 1,394 unbound "
    "sources. No finding targets a reviewed pair; the overall audit is STATIC_INCOMPLETE. "
    "The large input is digest-bound and reconstructible, not duplicated.\n\n"
    "The five missing declarations, 255 unreconciled projections, legacy callers, "
    "measurement promotion defect and full M1-M5 implementation remain open. "
    "These receipts are not native workload acceptance, actor licensing, carrier "
    "authentication, arbitrary-code sandboxing, Linux or live-service verification.\n"
).encode()
index = {"schema": "omega.functional-factory-native.custody.v1", "authority_effect": "None",
         "sources": [{"commit": SOURCE, "tree": TREE}], "runs": runs, "excluded_inputs": excluded,
         "files": [{"path": k, "bytes": len(v), "sha256": sha(v)} for k, v in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for name, raw in prepared.items():
    destination = DEST / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values()))}))

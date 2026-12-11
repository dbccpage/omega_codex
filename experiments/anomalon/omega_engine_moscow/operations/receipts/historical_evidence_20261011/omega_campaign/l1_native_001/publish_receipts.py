"""Retain quotient L1, dependency-review and full-input audit evidence."""
import hashlib
import json
import sys
from pathlib import Path
CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/l1-59be9d-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/l1-59be9d-python-001","binding":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-59be9d-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/l1-mutations-59be9d-001","driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/l1-59be9d-driver.py","binding_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-59be9d-driver.py","python_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/l1-dependency-review-mutation-59be9d.py","native_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/l1-native-mutation-59be9d.py","core_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/l1-core-mutation-59be9d.py"}''')
SOURCE, TREE = "59be9dc9d2ff0fe6227b07a81f3d6d717e9a5f4d", "1ca311026162188a6e005553721361e445e99a0a"
DEST = Path(sys.argv[1]).resolve()
if DEST.exists():
    raise SystemExit("NEW_CAPSULE_REQUIRED")
prepared = {}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def copy(path, relative):
    name = relative.as_posix()
    assert name not in prepared and (DEST / name).resolve().is_relative_to(DEST)
    prepared[name] = path.read_bytes()

def retain(directory, prefix, driver=None):
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE and receipt["authority_effect"] == "None"
    if driver:
        assert receipt["runner_sha256"] == sha(Path(CONFIG[driver]).read_bytes())
    copy(directory / "receipt.json", prefix / "receipt.json")
    for command in receipt["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            name = command["name"] + "." + stream + ".log"
            assert sha((directory / name).read_bytes()) == command[stream + "_sha256"]
            copy(directory / name, prefix / name)
    for name in ("pytest.junit.xml", "pytest.session.json"):
        if (directory / name).is_file():
            copy(directory / name, prefix / name)

native, python, binding, mutations = (Path(CONFIG[k]) for k in ("native", "python", "binding", "mutations"))
n, p = read(native / "receipt.json"), read(python / "receipt.json")
assert n["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert sum(r["executed"] for r in n["populations"]) == 275 and sum(r["failed"] for r in n["populations"]) == 1
assert p["status"] == "PASS" and p["pytest"]["counts"]["executed"] == 85
retain(native, Path("native"), "driver")
retain(python, Path("python"))
retain(binding, Path("binding"), "binding_driver")
for key in ("driver", "binding_driver", "python_mutation_driver", "native_mutation_driver", "core_mutation_driver"):
    copy(Path(CONFIG[key]), Path(key + ".py"))
audit = read(binding / "audit/receipt.json")
inventory = read(binding / "audit/inventory.json")
outcome = read(binding / "audit/native.stdout.log")
assert audit["source_commit"] == SOURCE and audit["source_tree"] == TREE and audit["status"] == "STATIC_INCOMPLETE"
assert outcome["audit"]["supplied_sources"] == 1419 and outcome["audit"]["supplied_bindings"] == 24
assert audit["finding_counts"]["UNBOUND_SOURCE"] == 1395
assert inventory["source_commit"] == SOURCE and inventory["source_tree"] == TREE
for stream in ("stdout", "stderr"):
    assert sha((binding / ("audit/native." + stream + ".log")).read_bytes()) == audit[stream + "_sha256"]
for name in ("receipt.json", "inventory.json", "native.stdout.log", "native.stderr.log"):
    copy(binding / "audit" / name, Path("binding/audit") / name)
excluded_raw = (binding / "audit/native.stdin.json").read_bytes()
assert sha(excluded_raw) == audit["input_sha256"] == inventory["input_sha256"]
excluded = [{"path": "binding/audit/native.stdin.json", "bytes": len(excluded_raw), "sha256": sha(excluded_raw),
             "disposition": "RECONSTRUCT_FROM_PINNED_GIT_OBJECTS_AND_RETAINED_INVENTORY; large redundant stdin not copied"}]
journal = read(mutations / "journal.json")
assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and journal["killed"] == 9 and journal["survived"] == []
for group, details in journal["groups"].items():
    for case in [*details["cases"], "restored"]:
        receipt = read(mutations / group / case / "receipt.json")
        expected = "BYTE_IDENTICAL_RESTORATION_PASSED" if case == "restored" else "EXPECTED_BYPASS_REJECTED"
        assert receipt["status"] == expected
        population = receipt["populations"][0]
        assert population["executed"] == (details["restored_population"] if case == "restored" else 1)
        retain(mutations / group / case, Path("mutations") / group / case, details["driver"].removesuffix(".py"))
copy(mutations / "journal.json", Path("mutations/journal.json"))
copy(Path(__file__), Path("publish_receipts.py"))
prepared["report.md"] = (
    "# Bound quotient L1 checkpoint\n\n"
    "AuthorityEffect: None. Windows-only and offline.\n\n"
    f"Source: {SOURCE}. Tree: {TREE}.\n\n"
    "Exact L1 evaluation binds a finite boundary and positive weights and requires "
    "a shared-verifier primal-dual certificate. It does not substitute raw mass for "
    "quotient distance or accept a valid certificate for another configured space. "
    "No optimizer, graph authentication or actor license is supplied.\n\n"
    "The owning functional package executed 262 cases: 261 passed, with the six "
    "unimplemented declarations remaining a registry failure. The 213 library tests, "
    "six documentation witnesses, all 13 native projection tests, 85 Python checks "
    "and both crates' all-target Clippy checks passed.\n\n"
    "The full-input binding audit remains STATIC_INCOMPLETE: 24 reviewed bindings, "
    "1,395 unbound of 1,419 Rust sources. Other inherited document/schema findings "
    "remain present. Large audit stdin is digest-bound and reconstructible from "
    "the pinned Git objects and retained inventory; it is not copied into the PR.\n\n"
    "Nine isolated exact-anchor bypasses failed their named completed tests: "
    "boundary, weights, shared denominator, review vocabulary, other-law preservation, "
    "old edges, self edges, duplicates and URN identity. Restorations passed 213 "
    "functional, 13 native projection and 78 Python projection tests. In-function "
    "panics caused by bypassing a typed refusal are retained as such, never setup credit.\n\n"
    "Legacy same-name imports are resolved to their actual package and remain "
    "unmigrated. M1-M5, native-host workloads, operational coverage and final runbooks "
    "remain incomplete; Linux and live-provider verification are not claimed.\n"
).encode()
index = {"schema": "omega.l1-native.custody.v1", "authority_effect": "None", "source_commit": SOURCE, "source_tree": TREE,
         "excluded_inputs": excluded, "files": [{"path": k, "bytes": len(v), "sha256": sha(v)} for k,v in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for path, raw in prepared.items():
    destination = DEST / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values()))}))

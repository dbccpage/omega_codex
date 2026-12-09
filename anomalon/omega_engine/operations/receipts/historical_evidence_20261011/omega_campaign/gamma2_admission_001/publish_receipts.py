"""Retain exact-source Gamma2 admission, bypass and binding evidence."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-96a8e4-native-001","python_original":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-96a8e4-python-001","python_current":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-15ee5b-python-001","binding":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-15ee5b-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-mutations-15ee5b-001","journal":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-mutation-journal-15ee5b.json","native_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-96a8e4-driver.py","binding_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-15ee5b-driver.py","library_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-native-mutation-15ee5b.py","conformance_mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/gamma2-conformance-mutation-15ee5b.py"}''')
ORIGINAL, ORIGINAL_TREE = "96a8e40ea49451f0e2c99d76047660602ea8c030", "79fccf59f3bfcfacf21927c5be5749a1dad6fb2a"
CURRENT, CURRENT_TREE = "15ee5bb3c6ca5c251c9a6cad08725dd9c9a665c0", "588f4e3a60d3b8e5015c3b29847e84e42b2de163"
SOURCE_PATH = "omega_engine/crates_rs/omega_functional/src/gamma2.rs"
ROOT, DEST = Path.cwd().resolve(), Path(sys.argv[1]).resolve()
if DEST.exists():
    raise SystemExit("NEW_CAPSULE_REQUIRED")
prepared, runs = {}, []


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def copy(path, relative):
    name = Path(relative).as_posix()
    assert name not in prepared and (DEST / name).resolve().is_relative_to(DEST)
    prepared[name] = Path(path).read_bytes()


def retain(directory, prefix, source, tree, driver=None):
    directory = Path(directory)
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == source and receipt["source_tree"] == tree
    assert receipt["authority_effect"] == "None"
    if driver:
        assert receipt["runner_sha256"] == sha(Path(CONFIG[driver]).read_bytes())
    runs.append({"path": prefix, "source_commit": source, "source_tree": tree,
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
assert sum(r["executed"] for r in native["populations"]) == 273
assert sum(r["passed"] for r in native["populations"]) == 272
retain(CONFIG["native"], "native", ORIGINAL, ORIGINAL_TREE, "native_driver")
for key, source, tree in (("python_original", ORIGINAL, ORIGINAL_TREE), ("python_current", CURRENT, CURRENT_TREE)):
    receipt = read(Path(CONFIG[key]) / "receipt.json")
    assert receipt["status"] == "PASS" and receipt["pytest"]["counts"]["executed"] == 13
    retain(CONFIG[key], key, source, tree)
retain(CONFIG["binding"], "binding", CURRENT, CURRENT_TREE, "binding_driver")
for driver in ("native_driver", "binding_driver", "library_mutation_driver", "conformance_mutation_driver"):
    copy(CONFIG[driver], driver + ".py")

binding = Path(CONFIG["binding"])
audit, inventory = read(binding / "audit/receipt.json"), read(binding / "audit/inventory.json")
outcome = read(binding / "audit/native.stdout.log")
assert audit["status"] == "STATIC_INCOMPLETE"
assert outcome["audit"]["supplied_sources"] == 1419 and outcome["audit"]["supplied_bindings"] == 25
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
assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and journal["killed"] == 21
assert journal["survived"] == [] and set(journal["completed"]) == set(journal["cases"])
mutations = Path(CONFIG["mutations"])
for case in journal["cases"]:
    receipt = read(mutations / case / "receipt.json")
    assert receipt["status"] == "EXPECTED_BYPASS_REJECTED"
    assert receipt["populations"][0]["executed"] == receipt["populations"][0]["failed"] == 1
    driver = "conformance_mutation_driver" if case == "exact-absolute-value" else "library_mutation_driver"
    retain(mutations / case, "mutations/" + case, CURRENT, CURRENT_TREE, driver)
for case, count, driver in (
    ("baseline", 222, "library_mutation_driver"), ("restored", 222, "library_mutation_driver"),
    ("conformance-baseline", 2, "conformance_mutation_driver"), ("conformance-restored", 2, "conformance_mutation_driver"),
):
    receipt = read(mutations / case / "receipt.json")
    expected = "UNMODIFIED_BASELINE_PASSED" if "baseline" in case else "BYTE_IDENTICAL_RESTORATION_PASSED"
    assert receipt["status"] == expected
    assert receipt["populations"][0]["executed"] == receipt["populations"][0]["passed"] == count
    retain(mutations / case, "mutations/" + case, CURRENT, CURRENT_TREE, driver)
copy(CONFIG["journal"], "mutations/journal.json")
before, after = (
    subprocess.check_output(["git", "cat-file", "blob", commit + ":" + SOURCE_PATH], cwd=ROOT)
    for commit in (ORIGINAL, CURRENT)
)
marker = b"\n#[cfg(test)]\nmod tests {"
assert before.count(marker) == after.count(marker) == 1
assert before != after and before.split(marker)[0] == after.split(marker)[0]
witness_change = {"before_commit": ORIGINAL, "after_commit": CURRENT, "path": SOURCE_PATH,
                  "production_prefix_sha256": sha(before.split(marker)[0]),
                  "scope": "Only the pre-unit-test production prefix is byte-identical; the full source is not. Later receipts bind the strengthened witnesses."}
copy(Path(__file__), "publish_receipts.py")
prepared["report.md"] = (
    "# Exact Gamma2 admission checkpoint\n\n"
    "AuthorityEffect: None. Windows-only and offline.\n\n"
    f"Implementation: {ORIGINAL}; tree {ORIGINAL_TREE}. "
    f"Canonical-wire witness follow-up: {CURRENT}; tree {CURRENT_TREE}.\n\n"
    "The implementation checkpoint executed 273 owning-package tests: 272 passed; "
    "the six-declaration registry gap remains the only failure. All 222 library cases, "
    "eight documentation witnesses, 13 Python cases and all-target Clippy passed.\n\n"
    "The follow-up strengthens serialization assertions without changing the production "
    "prefix. It is a distinct source commit, not a relabelled full-package run. "
    "Its 222 library cases, two conformance cases and 13 Python cases passed.\n\n"
    "Twenty-one isolated exact-anchor bypasses failed completed named tests. Restored "
    "runs passed all 222 library cases and both conformance cases. The old self-asserting "
    "certificate test is replaced; shape-only Gamma2Artifact claims cannot enter exact "
    "classification, and actual algebra is recomputed.\n\n"
    "The exact-source Git-object audit covers 1,419 Rust files: 25 reviewed bindings and "
    "1,394 unbound sources. No finding targets the reviewed pairs, but other corpus "
    "findings remain. Static binding is not behavioral or authority certification. "
    "Large audit stdin is digest-bound and reconstructible, not copied.\n\n"
    "The mathematical declarations, inert original file contract, Python mirrors, "
    "six native declarations and full M1-M5 acceptance remain open. No live provider, "
    "Linux, workload-completion, carrier-authentication or release claim is made.\n"
).encode()
index = {"schema": "omega.gamma2-native.custody.v1", "authority_effect": "None",
         "sources": [{"commit": ORIGINAL, "tree": ORIGINAL_TREE}, {"commit": CURRENT, "tree": CURRENT_TREE}],
         "runs": runs, "witness_change": witness_change, "excluded_inputs": excluded,
         "files": [{"path": k, "bytes": len(v), "sha256": sha(v)} for k, v in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for name, raw in prepared.items():
    destination = DEST / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values()))}))

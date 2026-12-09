"""Retain the rewired owning-package checkpoint without closing open gates."""
import hashlib, json, sys
from pathlib import Path
CONFIG = json.loads(r'''{"native":{"directory":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/functional-1e8f28-001","driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/functional-1e8f28-driver.py"},"python":{"directory":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/functional-python-1e8f28-001","driver":null},"bindings":{"directory":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-1e8f28-001","driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-1e8f28-driver.py"}}''')
SOURCE = "1e8f28b884032a99ff82fe6329a79577cdff1fd5"
TREE = "82d8328788c90c717f2619c3a433f55c66fca2b6"
output = Path(sys.argv[1]).resolve()
assert not output.exists()
output.mkdir(parents=True)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_bytes())
def copy(path, relative):
    destination = output / relative
    assert destination.resolve().is_relative_to(output) and not destination.exists()
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(path.read_bytes())
for group, conf in CONFIG.items():
    directory, prefix = Path(conf["directory"]), Path(group)
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE and receipt["authority_effect"] == "None"
    assert receipt["source_unchanged_after"] is True and receipt["tracked_dirty"] is False
    copy(directory / "receipt.json", prefix / "receipt.json")
    for command in receipt["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            name = command["name"] + "." + stream + ".log"
            assert sha((directory / name).read_bytes()) == command[stream + "_sha256"]
            copy(directory / name, prefix / name)
    for name in ("pytest.junit.xml", "pytest.session.json"):
        if (directory / name).is_file(): copy(directory / name, prefix / name)
    if conf["driver"]:
        assert receipt["runner_sha256"] == sha(Path(conf["driver"]).read_bytes())
        copy(Path(conf["driver"]), prefix / "driver.py")
native = read(Path(CONFIG["native"]["directory"]) / "receipt.json")
assert native["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert sum(p["passed"] for p in native["populations"]) == 215 and sum(p["failed"] for p in native["populations"]) == 1
assert next(c for c in native["commands"] if c["name"] == "all-target-clippy")["exit_code"] == 0
python = read(Path(CONFIG["python"]["directory"]) / "receipt.json")
assert python["status"] == "PASS" and python["pytest"]["counts"]["executed"] == 13
audit_dir = Path(CONFIG["bindings"]["directory"]) / "audit"
audit = read(audit_dir / "receipt.json")
assert audit["status"] == "STATIC_INCOMPLETE" and audit["finding_counts"]["UNBOUND_SOURCE"] == 1397
for name in ("receipt.json", "inventory.json", "native.stdout.log", "native.stderr.log"):
    copy(audit_dir / name, Path("bindings/audit") / name)
excluded = (audit_dir / "native.stdin.json").read_bytes()
copy(Path(__file__), Path("publish_receipts.py"))
report = [
    "# Canonical functional conformance checkpoint", "", "AuthorityEffect: None.", "",
    f"Windows-only clean source: {SOURCE}.",
    f"Tree: {TREE}. All receipts remain bound to this pre-port source.", "",
    "Owning-package acceptance executes 216 Rust tests: 215 pass and one fails.",
    "This includes all four integration targets, 180 library tests and one",
    "compile-time privacy documentation witness. No targets are empty or skipped.",
    "All-target Clippy passes. Thirteen Python custody/finite-fixture tests pass",
    "with eight workers, importlib, external basetemp and three files in one batch.", "",
    "The retired contract path and absent archive fixture setup failures are",
    "repaired. Six checked-in finite cases reach actual native Gamma2/trichotomy",
    "execution. Their expectations are independently derived in the fixture README.",
    "They do not establish engine-host workload, physical or authority acceptance.", "",
    "The remaining boundary failure is every_canonical_omega_functional_contract_is_registered:",
    "ten canonical declarations still have no registered native surfaces.",
    "The full Git-input binding audit has 17 reviewed source bindings and 1,397",
    "unbound Rust sources. It remains STATIC_INCOMPLETE. The index retains the",
    "raw audit and command output; the large stdin is reconstructible from Git",
    "objects and its exact digest remains recorded.", "",
    "Later native ports, corpus reconciliation and integration require new",
    "source-bound acceptance. These results do not close M1-M5, imply Linux or",
    "live-provider verification, or grant licensing, publication or release authority.", "",
]
(output / "report.md").write_text("\n".join(report), encoding="utf-8")
rows = []
for path in output.rglob("*"):
    if path.is_file():
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda r: r["path"].encode("utf-8"))
index = {"schema": "omega.functional-conformance.custody.v1", "authority_effect": "None",
         "source_commit": SOURCE, "source_tree": TREE, "files": rows,
         "excluded_native_input": {"bytes": len(excluded), "sha256": sha(excluded)}}
(output / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(rows), "bytes": sum(r["bytes"] for r in rows)}))

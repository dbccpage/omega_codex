"""Retain source-specific recovery evidence, including failed gates."""
import argparse, hashlib, json
from pathlib import Path
CONFIG = json.loads(r'''{"dependencies":{"source":"36b362c8207070e3f02ddeecfd3cec5b5b3b5465","tree":"4f8d8dae722d325ed99bfbe496173dc78b48c975","native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/math-dependencies-36b362-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/math-dependencies-python-36b362-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/generation-mutations-36b362-001","cases":["pending-population","source-digest","restored"],"driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/math-dependencies-36b362-driver.py","mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/generation-mutation-36b362-driver.py","python_count":68},"certified-mass":{"source":"1441bad82bd310965a33c1328c7e68b606db5c79","tree":"5b14d37fc237b85045efbea9ff30465d7bb68d76","native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/functional-1441bad-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/mass-python-1441bad-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/mass-mutations-1441bad-001","cases":["schema","carrier","dual-value","denominator","restored"],"driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/functional-1441bad-driver.py","mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/mass-mutation-1441bad-driver.py","python_count":67}}''')
p = argparse.ArgumentParser()
p.add_argument("--output", type=Path, required=True)
a = p.parse_args()
assert not a.output.exists()
a.output.mkdir(parents=True)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_bytes())
def copy(path, relative):
    destination = a.output / relative
    assert destination.resolve().is_relative_to(a.output.resolve()) and not destination.exists()
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(path.read_bytes())
def retain(directory, prefix, conf):
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == conf["source"] and receipt["source_tree"] == conf["tree"]
    assert receipt["authority_effect"] == "None"
    copy(directory / "receipt.json", prefix / "receipt.json")
    for command in receipt["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            name = f"{command['name']}.{stream}.log"
            assert sha((directory / name).read_bytes()) == command[stream + "_sha256"]
            copy(directory / name, prefix / name)
    for name in ("pytest.junit.xml", "pytest.session.json"):
        if (directory / name).is_file(): copy(directory / name, prefix / name)
excluded = []
for group, conf in CONFIG.items():
    native, python, mutations = (Path(conf[k]) for k in ("native", "python", "mutations"))
    n, py = read(native / "receipt.json"), read(python / "receipt.json")
    assert n["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
    assert py["status"] == "PASS" and py["pytest"]["counts"]["executed"] == conf["python_count"]
    assert n["source_unchanged_after"] and py["source_unchanged_after"]
    prefix = Path(group)
    retain(native, prefix / "checkpoint", conf)
    retain(python, prefix / "python", conf)
    assert n["runner_sha256"] == sha(Path(conf["driver"]).read_bytes())
    copy(Path(conf["driver"]), prefix / "checkpoint_driver.py")
    copy(Path(conf["mutation_driver"]), prefix / "mutation_driver.py")
    for case in conf["cases"]:
        receipt = read(mutations / case / "receipt.json")
        assert receipt["status"] == ("BYTE_IDENTICAL_RESTORATION_PASSED" if case == "restored" else "EXPECTED_BYPASS_REJECTED")
        assert receipt["runner_sha256"] == sha(Path(conf["mutation_driver"]).read_bytes())
        retain(mutations / case, prefix / "mutations" / case, conf)
    assert read(mutations / "journal.json")["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
    copy(mutations / "journal.json", prefix / "mutations/journal.json")
    if (native / "binding-audit").is_dir():
        for name in ("receipt.json", "inventory.json", "native.stdout.log", "native.stderr.log"):
            copy(native / "binding-audit" / name, prefix / "checkpoint/binding-audit" / name)
        raw = (native / "binding-audit/native.stdin.json").read_bytes()
        excluded.append({"group": group, "name": "binding-audit/native.stdin.json", "bytes": len(raw), "sha256": sha(raw),
                         "reason": "External full input reconstructible from pinned Git objects; digest retained."})
copy(Path(__file__), Path("publish_receipts.py"))
lines = [
    "# Functional contract recovery and certified-mass checkpoint", "", "AuthorityEffect: None.", "",
    "These are two distinct clean-source Windows checkpoints. Later fixture-path",
    "repairs and subsequent implementation are not certified by these earlier runs.", "",
    "| Source | Python passed | Rust executed | Rust passed | Rust failed |",
    "| --- | ---: | ---: | ---: | ---: |",
]
for group, conf in CONFIG.items():
    n = read(Path(conf["native"]) / "receipt.json")
    rows = n["populations"]
    lines.append(f"| {conf['source']} | {conf['python_count']} | {sum(r['executed'] for r in rows)} | {sum(r['passed'] for r in rows)} | {sum(r['failed'] for r in rows)} |")
lines += [
    "", "## Meaning of the results", "",
    "The dependency checkpoint restores fourteen pinned identities. Its complete",
    "named math population and dependency lookup now execute; the authored",
    "Gamma2/Phi1 lifecycle disagreement remains a failed gate. Six restored",
    "identities still lack behavioral definitions and enforcement. There are",
    "73 reviewed projections and 258 unresolved inputs; strict completion refuses.",
    "The full-input binding audit remains STATIC_INCOMPLETE.", "",
    "The certified-mass checkpoint passes all 180 native library tests. Its",
    "versioned wire replays complete primal-dual evidence, rejects malformed",
    "input and exposes immutable evidence. Caller-supplied identity labels are",
    "not authenticated by this module. The documentation test is a compile-time",
    "private-field witness, not a native host workload.", "",
    "Fourteen integration tests failed while trying to read retired/absent",
    "contract or archive-fixture paths. These are test fixture setup failures:",
    "they earn no runtime behavior or mutation-kill credit. All-target Clippy",
    "also fails on an inherited ten-argument observer test helper. Both failures",
    "are retained verbatim rather than omitted from the owning-package results.", "",
    "## Isolated bypasses and restoration", "",
    "At the dependency source, missing-unreconciled-output and source-digest",
    "bypasses each fail the specifically named Python negative fixture.",
    "Byte-identical restoration passes all 63 projection tests.", "",
    "At the certified-mass source, schema, zero-carrier, dual-value and rational",
    "denominator bypasses each fail one named, completed Rust test body.",
    "Byte-identical restoration passes all 180 native library tests. Each",
    "receipt pins its changed anchor, raw output, binary, source tree, toolchain",
    "and lockfile. Rejected patch attempts earn no kill credit.", "",
    "## Nonclaims and replay", "",
    "No operational-completeness, whole-workspace, actor-licensing, live-provider,",
    "Linux, native-host workload, campaign-completion or release claim is made.",
    "M1-M5 remain open. Run the retained drivers at their own clean source commits;",
    "mutation drivers observe exact externally applied changes in an isolated",
    "worktree and never edit source themselves. The index hashes every retained",
    "artifact except itself. Historical red receipts remain historical.", "",
]
(a.output / "report.md").write_text("\n".join(lines), encoding="utf-8")
rows = []
for path in a.output.rglob("*"):
    if path.is_file():
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(a.output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda r: r["path"].encode("utf-8"))
index = {"schema": "omega.functional-recovery.custody.v1", "authority_effect": "None",
         "sources": {name: {"commit": c["source"], "tree": c["tree"]} for name, c in CONFIG.items()},
         "excluded_inputs": excluded, "files": rows}
(a.output / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(rows), "bytes": sum(r["bytes"] for r in rows)}))


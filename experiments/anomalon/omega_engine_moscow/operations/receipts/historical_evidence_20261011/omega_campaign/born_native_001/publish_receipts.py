"""Retain a native port and every bypass outcome, including a surviving guard."""
import hashlib, json, sys
from pathlib import Path
CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/functional-a477be-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/born-python-a477be-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/born-mutations-a477be-001","driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/functional-a477be-driver.py","mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/born-mutation-a477be-driver.py"}''')
SOURCE = "a477befecafdd9b3588f3573342f9e651439420c"
TREE = "67ea76c5f72e001471ebaaaeedf4656cfdb391cf"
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
def retain(directory, prefix):
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE and receipt["authority_effect"] == "None"
    copy(directory / "receipt.json", prefix / "receipt.json")
    for command in receipt["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            name = command["name"] + "." + stream + ".log"
            assert sha((directory / name).read_bytes()) == command[stream + "_sha256"]
            copy(directory / name, prefix / name)
    for name in ("pytest.junit.xml", "pytest.session.json"):
        if (directory / name).is_file(): copy(directory / name, prefix / name)
native, python, mutations = (Path(CONFIG[k]) for k in ("native", "python", "mutations"))
n, p = read(native / "receipt.json"), read(python / "receipt.json")
assert n["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert sum(r["executed"] for r in n["populations"]) == 224 and sum(r["failed"] for r in n["populations"]) == 1
assert p["status"] == "PASS" and p["pytest"]["counts"]["executed"] == 11
retain(native, Path("native"))
retain(python, Path("python"))
for key in ("driver", "mutation_driver"):
    source = Path(CONFIG[key])
    copy(source, Path(key + ".py"))
assert n["runner_sha256"] == sha(Path(CONFIG["driver"]).read_bytes())
journal = read(mutations / "journal.json")
assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED_WITH_ONE_SURVIVOR"
for case in [*journal["cases"], "restored"]:
    receipt = read(mutations / case / "receipt.json")
    assert receipt["runner_sha256"] == sha(Path(CONFIG["mutation_driver"]).read_bytes())
    if case == "empty-amplitudes":
        assert receipt["status"] == "FAILED" and receipt["error"] == "EXPECTED_BYPASS_NOT_REJECTED"
        assert next(c for c in receipt["commands"] if c["name"] == "native-witness")["exit_code"] == 0
    else:
        assert receipt["status"] == ("BYTE_IDENTICAL_RESTORATION_PASSED" if case == "restored" else "EXPECTED_BYPASS_REJECTED")
    retain(mutations / case, Path("mutations") / case)
copy(mutations / "journal.json", Path("mutations/journal.json"))
copy(Path(__file__), Path("publish_receipts.py"))
lines = [
    "# Exact finite Born-kernel checkpoint", "", "AuthorityEffect: None.", "",
    f"Clean Windows source: {SOURCE}.",
    f"Tree: {TREE}. This receipt predates the redundant-guard cleanup.", "",
    "The native port applies a declared squared-modulus representation with exact",
    "rational arithmetic. It does not derive the Born rule, validate physical",
    "states, authenticate provenance or confer authority.", "",
    "Owning-package replay executes 224 Rust tests: 223 pass and the existing",
    "registry-coverage test fails on nine other declaration-only surfaces.",
    "The library population is 187; all seven new normalization witnesses pass.",
    "Both privacy documentation tests are compile-time witnesses. All-target",
    "Clippy passes. Eleven Python migration/custody tests pass in one batch with",
    "eight workers, importlib and an external temporary directory.", "",
    "## Isolated bypass outcomes", "",
    "Six exact-anchor changes are caught by one named completed test each:",
    "empty weights, malformed rational denominator, negative weight, zero total,",
    "omitted normalization and omitted imaginary contribution. Each receipt binds",
    "the changed production bytes, native binary, lockfile, toolchain and output.", "",
    "The empty-amplitude guard mutation survives: the empty vector still reaches",
    "from_weights, which returns the same typed EmptyInput refusal. It receives",
    "no kill credit. The corresponding driver correctly exits failed and its",
    "raw green test output is retained. The next source change removes that",
    "redundant guard rather than inventing a second observable refusal contract.", "",
    "After all seven experiments, byte-identical restoration passes every one",
    "of the 187 library tests. The journal preserves both killed and surviving",
    "cases; restoration does not turn the survivor into a killed mutant.", "",
    "These results do not certify later source, complete caller migration, the",
    "other nine registry declarations, governance completeness, native-host",
    "workload acceptance, Linux or live providers. M1-M5 remain open.", "",
]
(output / "report.md").write_text("\n".join(lines), encoding="utf-8")
rows = []
for path in output.rglob("*"):
    if path.is_file():
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda r: r["path"].encode("utf-8"))
index = {"schema": "omega.born-native.custody.v1", "authority_effect": "None",
         "source_commit": SOURCE, "source_tree": TREE, "files": rows}
(output / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(rows), "bytes": sum(r["bytes"] for r in rows)}))

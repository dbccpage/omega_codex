"""Retain Windows finite norm diagnostics and the resolved witness-selection gap."""
import hashlib
import json
import sys
from pathlib import Path
CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/norms-b20957-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/norms-b20957-python-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/norms-mutations-b20957-001","driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/norms-b20957-driver.py","mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/norms-mutation-b20957-driver.py","zero_path_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/norms-zero-path-b20957-driver.py"}''')
SOURCE = "b20957416ed54c4cdf2a16e6f6b319edc2440332"
TREE = "7c046027c73bc29487f90a7d1ce9c1ccb8bc9d43"
output = Path(sys.argv[1]).resolve()
if output.exists():
    raise SystemExit("NEW_CAPSULE_REQUIRED")
output.mkdir(parents=True)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def copy(path, relative):
    destination = output / relative
    assert destination.resolve().is_relative_to(output) and not destination.exists()
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(path.read_bytes())

def retain(directory, prefix, driver=None):
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == SOURCE and receipt["source_tree"] == TREE and receipt["authority_effect"] == "None"
    if driver:
        assert receipt["runner_sha256"] == sha(Path(CONFIG[driver.removesuffix(".py")]).read_bytes())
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

native, python, mutations = (Path(CONFIG[k]) for k in ("native", "python", "mutations"))
n, p = read(native / "receipt.json"), read(python / "receipt.json")
assert n["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert sum(r["executed"] for r in n["populations"]) == 251 and sum(r["failed"] for r in n["populations"]) == 1
assert p["status"] == "PASS" and p["pytest"]["counts"]["executed"] == 70
retain(native, Path("native"), "driver.py")
retain(python, Path("python"))
for key in ("driver", "mutation_driver", "zero_path_driver"):
    copy(Path(CONFIG[key]), Path(key + ".py"))
journal = read(mutations / "journal.json")
assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED_WITH_RESOLVED_WITNESS_GAP"
assert len(journal["killed"]) == 9 and journal["survived"] == ["zero-convention"]
for case in [*journal["cases"], *journal["restorations"]]:
    receipt = read(mutations / case / "receipt.json")
    expected = "BYTE_IDENTICAL_RESTORATION_PASSED" if case in journal["restorations"] else "EXPECTED_BYPASS_REJECTED"
    if case == "zero-convention":
        expected = "FAILED"
        assert receipt["error"] == "EXPECTED_BYPASS_NOT_REJECTED" and receipt["populations"] == []
        assert receipt["commands"][-1]["exit_code"] == 0
    assert receipt["status"] == expected
    retain(mutations / case, Path("mutations") / case, journal["driver_by_case"][case])
for name in ("journal.json", "preflight_attempts.json"):
    copy(mutations / name, Path("mutations") / name)
copy(Path(__file__), Path("publish_receipts.py"))
(output / "report.md").write_text(
    "# Finite Lp diagnostics checkpoint\n\n"
    "AuthorityEffect: None. Windows-only and offline.\n\n"
    f"Source: {SOURCE}. Tree: {TREE}.\n\n"
    "The finite floating result is explicitly approximate. No exact quotient "
    "certificate, certified rounding bound or quantum-state validation is claimed. "
    "Independent 100-digit Decimal cases exercise binary floating input values.\n\n"
    "Owning-package execution: 251 native tests, 250 passed and one registry gate "
    "failed on seven remaining declarations. All 203 library tests, five compile-time "
    "documentation witnesses, all-target Clippy and 70 Python cases passed.\n\n"
    "Nine distinct production anchors were bypassed. Eight initial selected tests "
    "failed. The original zero-convention selection survived and is retained as "
    "FAILED with producer exit zero. A follow-up selected the pre-existing nonempty "
    "zero-vector witness: the byte-identical bypass decisively failed that test. "
    "This repairs the witness mapping, not production or test code. Both byte-identical "
    "restoration replays passed 203 library tests. Two orchestrator preflight mistakes "
    "were caught before compilation and receive no kill credit.\n\n"
    "The remaining declarations, corpus reconciliation, legacy migration, native "
    "acceptance workloads, actor licensing and M1-M5 remain unfinished. "
    "No Linux, live-provider or campaign-completion claim.\n", encoding="utf-8")
rows = []
for path in output.rglob("*"):
    if path.is_file():
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda row: row["path"].encode("utf-8"))
index = {"schema": "omega.norms-native.custody.v1", "authority_effect": "None", "source_commit": SOURCE, "source_tree": TREE, "files": rows}
(output / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(rows), "bytes": sum(row["bytes"] for row in rows)}))

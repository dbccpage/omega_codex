"""Retain exact finite dual-checkpoint bytes, with no campaign-completion credit."""
import hashlib
import json
import sys
from pathlib import Path
CONFIG = json.loads(r'''{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dual-2d0aa3-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dual-2d0aa3-python-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dual-mutations-2d0aa3-001","driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dual-2d0aa3-driver.py","mutation_driver":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dual-mutation-2d0aa3-driver.py"}''')
SOURCE = "2d0aa3f2ea47ef82149fb0c8efc30c29142676fb"
TREE = "17daa6b83238827a7fa27c86b37d95a9f838072b"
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
        if (directory / name).is_file():
            copy(directory / name, prefix / name)

native, python, mutations = (Path(CONFIG[k]) for k in ("native", "python", "mutations"))
n, p = read(native / "receipt.json"), read(python / "receipt.json")
assert n["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert sum(r["executed"] for r in n["populations"]) == 241 and sum(r["failed"] for r in n["populations"]) == 1
assert p["status"] == "PASS" and p["pytest"]["counts"]["executed"] == 70
retain(native, Path("native"))
retain(python, Path("python"))
for key in ("driver", "mutation_driver"):
    copy(Path(CONFIG[key]), Path(key + ".py"))
assert n["runner_sha256"] == sha(Path(CONFIG["driver"]).read_bytes())
journal = read(mutations / "journal.json")
assert journal["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED" and len(journal["killed"]) == 9 and journal["survived"] == []
for case in [*journal["cases"], "restored"]:
    receipt = read(mutations / case / "receipt.json")
    assert receipt["runner_sha256"] == sha(Path(CONFIG["mutation_driver"]).read_bytes())
    assert receipt["status"] == ("BYTE_IDENTICAL_RESTORATION_PASSED" if case == "restored" else "EXPECTED_BYPASS_REJECTED")
    retain(mutations / case, Path("mutations") / case)
copy(mutations / "journal.json", Path("mutations/journal.json"))
copy(Path(__file__), Path("publish_receipts.py"))
(output / "report.md").write_text(
    "# Exact native dual lower-bound checkpoint\n\n"
    "AuthorityEffect: None. Windows-only and offline.\n\n"
    f"Source: {SOURCE}. Tree: {TREE}.\n\n"
    "The native verifier establishes an exact unweighted dual lower bound, "
    "not equality with the primal optimum. An independent fixture has a valid "
    "lower bound two below quotient distance four. Historical declaration bytes "
    "and the legacy Python implementation remain unchanged.\n\n"
    "Owning-package execution: 241 native tests, 240 passed and one registry "
    "gate failed on eight remaining declarations. All 194 library tests, four "
    "compile-time documentation witnesses and all-target Clippy passed. "
    "Seventy Python tests passed in one eight-worker/importlib batch of three files.\n\n"
    "Nine isolated exact-anchor bypasses failed their named completed tests: "
    "empty input, dimensions, boundary rows, raggedness, denominator, negative "
    "claim, annihilation, unit bound and pairing. Several bypasses cause an "
    "in-function panic instead of the required typed refusal; raw output preserves "
    "that distinction. No fixture/compiler setup error receives kill credit. "
    "Byte-identical restoration passed all 194 library tests.\n\n"
    "The broader contract corpus, remaining native declarations, migration, "
    "actor licensing, both native-host workloads and M1-M5 acceptance remain "
    "unfinished. No Linux, live-provider, authority or campaign-completion claim.\n",
    encoding="utf-8",
)
rows = []
for path in output.rglob("*"):
    if path.is_file():
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda row: row["path"].encode("utf-8"))
index = {"schema": "omega.dual-native.custody.v1", "authority_effect": "None", "source_commit": SOURCE, "source_tree": TREE, "files": rows}
(output / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(rows), "bytes": sum(row["bytes"] for row in rows)}))

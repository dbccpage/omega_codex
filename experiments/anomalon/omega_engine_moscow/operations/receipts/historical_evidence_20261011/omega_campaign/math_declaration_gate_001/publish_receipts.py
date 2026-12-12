"""Retain exact-source math declaration evidence, including open-gate failures."""
import argparse
import hashlib
import json
from pathlib import Path

p = argparse.ArgumentParser()
for name in ("native", "python", "mutations", "driver", "mutation-driver", "output"):
    p.add_argument("--" + name, type=Path, required=True)
a = p.parse_args()
source = "25c507f2815fabdc8d90c395e3f4308056802e19"
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_bytes())
native, python = read(a.native / "receipt.json"), read(a.python / "receipt.json")
assert native["source_commit"] == python["source_commit"] == source
assert native["source_tree"] == python["source_tree"]
assert native["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
assert python["status"] == "PASS" and python["pytest"]["counts"]["executed"] == 103
assert read(a.mutations / "journal.json")["state"] == "BYTE_IDENTICAL_RESTORATION_PASSED"
assert not a.output.exists(), "preserve existing receipts"
a.output.mkdir(parents=True)
def copy(path, relative):
    destination = a.output / relative
    assert destination.resolve().is_relative_to(a.output.resolve()) and not destination.exists()
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(path.read_bytes())
def retain(directory, prefix):
    receipt = read(directory / "receipt.json")
    assert receipt["source_commit"] == source and receipt["authority_effect"] == "None"
    copy(directory / "receipt.json", prefix / "receipt.json")
    for command in receipt["commands"]:
        assert command["failure"] is None
        for stream in ("stdout", "stderr"):
            name = f"{command['name']}.{stream}.log"
            assert sha((directory / name).read_bytes()) == command[f"{stream}_sha256"]
            copy(directory / name, prefix / name)
    for name in ("pytest.junit.xml", "pytest.session.json"):
        if (directory / name).exists(): copy(directory / name, prefix / name)
retain(a.native, Path("checkpoint"))
retain(a.python, Path("python"))
for name in ("receipt.json", "inventory.json", "native.stdout.log", "native.stderr.log"):
    copy(a.native / "binding-audit" / name, Path("checkpoint/binding-audit") / name)
for case in ("review-debate", "firewall-law", "lifecycle", "schema-drop", "restored"):
    r = read(a.mutations / case / "receipt.json")
    assert r["status"] == ("BYTE_IDENTICAL_RESTORATION_PASSED" if case == "restored" else "EXPECTED_BYPASS_REJECTED")
    retain(a.mutations / case, Path("mutations") / case)
copy(a.mutations / "journal.json", Path("mutations/journal.json"))
copy(a.driver, Path("checkpoint_driver.py"))
copy(a.mutation_driver, Path("mutation_driver.py"))
copy(Path(__file__), Path("publish_receipts.py"))
lines = [
    "# Math definition and declaration-gate checkpoint", "", "AuthorityEffect: None.", "",
    f"Windows-only, offline source: `{source}`; tree `{native['source_tree']}`.", "",
    "This checkpoint restores two deleted build inputs with Git provenance and",
    "preserves their authored lifecycle and law. It does not establish operational",
    "implementation of the declarations. The earlier evidence capsules remain",
    "bound to their own source commits.", "",
    "## Executed checks", "",
    "Python: 103 collected, executed and passed; no skips, xfails or setup errors.",
    "One batch of three files used eight workers, importlib and external basetemp.", "",
    "| Native target | Executed | Passed | Failed |",
    "| --- | ---: | ---: | ---: |",
]
for r in native["populations"]:
    lines.append(f"| {r['name']} | {r['executed']} | {r['passed']} | {r['failed']} |")
lines += [
    "", "The six functional trichotomy tests are a selected production subset;",
    "167 unrelated tests were filtered out. Both contract packages passed",
    "all-target Clippy with warnings denied.", "",
    "## Decisive mutations", "",
    "Four isolated exact-anchor changes were each caught by their named test:",
    "noncanonical-debate review dropping law, floating-firewall keyword spoofing,",
    "nested lifecycle promotion, and silent malformed/unknown-schema dropping.",
    "The latter three mutate declaration-gate code, not native engine evaluation.",
    "Raw failures prove completed test bodies, not compiler or setup failures.",
    "Byte-identical restoration passed six Rust witnesses and 55 Python tests.",
    "The journal records two rejected setup/patch attempts with no kill credit.", "",
    "## Open findings and nonclaims", "",
    "The complete math population executed five tests: two passed and three failed.",
    "The missing-contract/dependency and lifecycle findings remain open; no expected",
    "failure was converted into acceptance. Review accounts for 59 of 317 local",
    "definitions; 258 remain unreconciled and strict completion exits 2.",
    "The complete-input audit covers 1,414 Rust sources and 774 governance YAML",
    "files, with 11 reviewed bindings. It exits 1 with STATIC_INCOMPLETE and",
    "1,403 unbound Rust sources. M1-M5 remain incomplete.", "",
    "These receipts do not claim actual native workload acceptance, runtime",
    "floating-input rejection, actor licensing, all Rust review, Linux portability,",
    "live providers, campaign completion or release authority.", "",
    "Raw outputs, tool/lock/binary identities and executed drivers are retained.",
    "The large native stdin remains external and reconstructible from source Git",
    "objects. index.json hashes every retained file except itself.", "",
]
(a.output / "report.md").write_text("\n".join(lines), encoding="utf-8")
rows = []
for path in a.output.rglob("*"):
    if path.is_file():
        raw = path.read_bytes()
        rows.append({"path": path.relative_to(a.output).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
rows.sort(key=lambda r: r["path"].encode("utf-8"))
excluded = a.native / "binding-audit/native.stdin.json"
index = {"schema": "omega.math-declaration.custody.v1", "authority_effect": "None",
         "tested_source": source, "files": rows,
         "excluded_native_input": {"bytes": excluded.stat().st_size, "sha256": sha(excluded.read_bytes())}}
(a.output / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(rows), "bytes": sum(r["bytes"] for r in rows)}))

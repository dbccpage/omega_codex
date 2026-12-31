#!/usr/bin/env python3
"""Reaudit the retired Python contract modules against git and the kept YAML.

    python3 tools/audit_contracts.py            # check contract_migration.json; exit 1 on any difference
    python3 tools/audit_contracts.py --write    # rewrite its `entries`
    python3 tools/audit_contracts.py --search   # also search the whole repository for consumers (about 30 s)

Run from code/. The deleted files are read from git at BASE, so that commit must
be present. Each one is run in this process: it only builds a pydantic model.
"""
import ast
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

import yaml

CODE = Path(__file__).resolve().parents[1]
ROOT = CODE.parent
sys.path.insert(0, str(CODE))
from frontend.contracts import ContractDescriptor  # noqa: E402

BASE = "b84017a30dc06f391e22760d94424195836d0e05"
HERE = "atlas/ANA-004-SYMBOLGAME/"
LEDGER = CODE / "contract_migration.json"
EXPORTED = ["ContractModel", "RAW_CONTRACT_JSON", "CONTRACT_DATA", "CONTRACT", "JSON_SCHEMA", "validate_contract"]
PLACEHOLDER = "urn:omega:unnamed"
# Files that contain the name of a retired module and are not consumers of it.
EXPLAINED = {
    "omega_engine/pmo/plans/aleph_2_omega/duplicates.csv":
        "a stored list of duplicate files under omega_engine_government/_law, a folder that no longer exists",
    HERE + "code/contract_migration.json": "this ledger",
    HERE + "code/tests/integration/test_migration.py": "the test of this ledger",
    HERE + "REPORT_PROGRAMME.md": "the record, which names the module that behaved differently",
}


def git(*args, data=None):
    return subprocess.run(["git", "-C", str(ROOT), *args], input=data, check=True, capture_output=True).stdout


def retired():
    out = git("ls-tree", "-r", BASE, "--", ".").decode().splitlines()
    rows = [line.split("\t") for line in out]
    rows = [(path, meta.split()[2]) for meta, path in rows if path.endswith("_contract.py")]
    packed = git("cat-file", "--batch", data="".join(blob + "\n" for _, blob in rows).encode())
    for path, blob in rows:
        head, _, packed = packed.partition(b"\n")
        size = int(head.split()[2])
        yield path, blob, packed[:size]
        packed = packed[size + 1:]


def declared(tree):
    for node in tree.body:
        if isinstance(node, (ast.ClassDef, ast.FunctionDef)):
            yield node.name
        elif isinstance(node, (ast.Assign, ast.AnnAssign)):
            yield (node.targets[0] if isinstance(node, ast.Assign) else node.target).id


def audit(path, blob, source):
    assert list(declared(ast.parse(source))) == EXPORTED, f"{path}: other declarations"
    kept = path.replace("_contract.py", ".contract.yaml")
    text = (ROOT / kept).read_bytes()
    data = json.loads(json.dumps(yaml.safe_load(text), default=str))
    old = {"__name__": "retired"}
    exec(compile(source, path, "exec"), old)
    differences = []
    if old["CONTRACT_DATA"] != data:
        differences.append("DATA DIFFERS")
    before, after = old["CONTRACT"], ContractDescriptor.model_validate(data)
    if before.model_dump(exclude_unset=True) != after.model_dump(exclude_unset=True):
        differences.append("SET FIELDS DIFFER")
    for name in type(before).model_fields:
        was, now = getattr(before, name), getattr(after, name)
        if was != now:
            differences.append(f"{name}: {was!r} -> {now!r}")
    # The defaults of a class were its own contract's identity, except for one.
    default = type(before).model_fields["contract_id"].default
    if default != data.get("contract_id"):
        assert default == PLACEHOLDER, path
    try:
        old["validate_contract"]()
        validates = True
    except ModuleNotFoundError as error:
        validates = f"never ran: {error}"
    return {"retired": path, "blob": blob, "sha256": hashlib.sha256(source).hexdigest(), "kept": kept,
            "kept_sha256": hashlib.sha256(text).hexdigest(), "data_equal": old["CONTRACT_DATA"] == data,
            "differences": differences}, validates


def search(stems):
    """Tracked files that name a retired module, in code, configuration or prose."""
    hits = {}
    for line in git("grep", "--full-name", "-nIF", "_contract", "--", ":/", ":(top,exclude)*_contract.py").decode(errors="replace").splitlines():
        path, _, text = line.split(":", 2)
        for word in set(re.findall(r"\w+", text)) & stems:
            hits.setdefault(path, set()).add(word)
    imports = git("grep", "--full-name", "-nIE", r"^\s*(from|import) .*_contract\b", "--", ":/*.py").decode()
    for line in imports.splitlines():
        for word in set(re.findall(r"\w+", line.split(":", 2)[2])) & stems:
            hits.setdefault(line.split(":")[0], set()).add(word)
    return {path: sorted(words) for path, words in hits.items() if path not in EXPLAINED}


def dump(ledger):
    """One entry to a line, so the file stays short and its differences readable."""
    head = {k: v for k, v in ledger.items() if k != "entries"}
    rows = ",\n".join("  " + json.dumps(e, ensure_ascii=False) for e in ledger["entries"])
    return json.dumps(head, indent=1, ensure_ascii=False)[:-2] + ',\n "entries": [\n' + rows + "\n ]\n}\n"


def main():
    results = [audit(*row) for row in retired()]
    entries = [r[0] for r in results]
    ledger = json.loads(LEDGER.read_text())
    if "--write" in sys.argv:
        ledger["entries"] = entries
        LEDGER.write_text(dump(ledger))
    problems = [e["retired"] for e in entries if not e["data_equal"]]
    if ledger["entries"] != entries:
        problems.append("contract_migration.json is out of date")
    if any((ROOT / e["retired"]).exists() for e in entries):
        problems.append("a retired module is back")
    if "--search" in sys.argv:
        found = search({Path(e["retired"]).stem for e in entries})
        problems += [f"possible consumer: {p} names {len(w)}, such as {w[0]}" for p, w in found.items()]
    print(f"{len(entries)} retired modules, {sum(e['data_equal'] for e in entries)} with data equal to the kept YAML, "
          f"{sum(bool(e['differences']) for e in entries)} that behave differently")
    print("validate_contract():", sorted({str(r[1]) for r in results}))
    print("\n".join(problems) or "no problems")
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())

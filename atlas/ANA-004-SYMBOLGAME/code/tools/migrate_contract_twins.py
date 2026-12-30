#!/usr/bin/env python3
"""Verify that each generated Python contract twin carries nothing its sibling
YAML does not, then record the fact and delete the twin.

Run once from atlas/ANA-004-SYMBOLGAME: python3 -I code/tools/migrate_contract_twins.py
It refuses to delete anything unless every twin passes.
"""
import ast, hashlib, json, sys
from pathlib import Path

import yaml

sys.path.insert(0, str(Path("code").resolve()))
from frontend.contracts import ContractDescriptor  # noqa: E402

BOILERPLATE = ["ContractModel", "RAW_CONTRACT_JSON", "CONTRACT_DATA", "CONTRACT", "JSON_SCHEMA",
               "validate_contract"]


def defined(node):
    if isinstance(node, (ast.ClassDef, ast.FunctionDef)):
        return node.name
    if isinstance(node, (ast.Assign, ast.AnnAssign)):
        return (node.targets[0] if isinstance(node, ast.Assign) else node.target).id
    return None


def main():
    twins = sorted(Path(".").rglob("*_contract.py"))
    rows, shapes = [], set()
    for twin in twins:
        source = twin.read_bytes()
        tree = ast.parse(source)
        names = [n for n in map(defined, tree.body) if n]
        assert names == BOILERPLATE, f"{twin}: unexpected declarations {names}"
        cls = next(n for n in tree.body if isinstance(n, ast.ClassDef))
        fields = tuple((s.target.id, ast.unparse(s.annotation)) for s in cls.body if isinstance(s, ast.AnnAssign)
                       and s.target.id != "model_config")
        shapes.add((fields, sum(isinstance(s, ast.FunctionDef) for s in cls.body)))
        raw = next(n.value.value for n in tree.body if defined(n) == "RAW_CONTRACT_JSON")
        sibling = twin.with_name(twin.name.replace("_contract.py", ".contract.yaml"))
        data = yaml.safe_load(sibling.read_text(encoding="utf-8"))
        assert json.loads(raw) == json.loads(json.dumps(data, default=str)), f"{twin}: data differs from {sibling}"
        ContractDescriptor.model_validate(data)
        rows.append({
            "original_path": str(twin), "original_sha256": hashlib.sha256(source).hexdigest(),
            "replacement": [str(sibling), "code/frontend/contracts.py::ContractDescriptor"],
            "migration_mechanism": "no conversion: the YAML already holds the data",
            "preserved": "all data (parsed equality with RAW_CONTRACT_JSON); open field set",
            "consumers": [], "verification": "declarations, field list, data equality, model validation",
            "deletion_status": "DELETED"})
    assert len(shapes) == 1 and next(iter(shapes))[1] == 0, f"twins are not one model: {len(shapes)} shapes"
    for twin in twins:
        twin.unlink()
    print(json.dumps(rows))


main()

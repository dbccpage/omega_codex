"""Check migration custody; native behavior requires separate execution receipts."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification import symbol_game_attack_surface as objects
from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/verified_obstruction_mass_001/migration.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def test_native_mass_migration_binds_each_changed_native_source_and_contract():
    migration = read()
    assert migration["authority_effect"] == "None"
    assert migration["wire_schema"] == "omega.verified-obstruction-mass.v1"
    assert migration["compatibility"] == "BREAKING_REPLACEMENT_OF_UNVERSIONED_UNCHECKED_SCALAR_API"
    assert len(migration["reviewed_bindings"]) == 3
    bindings = json.loads((ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json").read_bytes())
    for row in migration["reviewed_bindings"]:
        assert row in bindings and row["owner"] == "omega_functional"
        assert sha((ROOT / row["source"]).read_bytes()) == row["source_sha256"]
        assert sha((ROOT / row["document"]).read_bytes()) == row["document_sha256"]
        doc = _document((ROOT / row["document"]).read_bytes(), row["document"])
        assert doc["contract_id"] == row["contract_id"]
        assert doc["file"] == row["declared_file"]
        assert doc["authority_effect"] == "none" and doc["runtime_enforcement"] is True


def test_retired_direct_constructor_census_replays_all_tracked_rust_objects():
    migration = read()
    source = migration["source_commit_before_changes"]
    tree = objects._tree_entries(ROOT, objects.resolve_commit(ROOT, source))
    callers = []
    count = 0
    pattern = re.compile(rb"\bObstructionMass::(?:new|from_verified_phi1)\s*\(")
    with objects._BatchBlobReader(ROOT) as reader:
        for path, entry in sorted(tree.items()):
            if path.endswith(".rs") and entry.object_type == "blob":
                count += 1
                if pattern.search(reader.read(entry.oid)):
                    callers.append(path)
    assert count > 0
    assert callers == ["omega_engine/crates_rs/omega_functional/src/obstruction_mass.rs"]
    assert migration["rust_constructor_census"]["external_tracked_constructor_callers"] == 0
    assert callers == migration["rust_constructor_census"]["declaration_and_callsite_files"]


def test_file_contracts_name_real_tests_without_claiming_execution():
    for row in read()["reviewed_bindings"]:
        doc = _document((ROOT / row["document"]).read_bytes(), row["document"])
        source = (ROOT / row["source"]).read_text(encoding="utf-8")
        assert doc["required_tests"] and doc["does_not_own"]
        for node in doc["required_tests"]:
            name = node.rsplit("::", 1)[-1]
            assert re.search(r"#\[test\]\s*fn\s+" + re.escape(name) + r"\(", source)
        for marker in doc["required_substrings"]:
            assert marker in source


def test_math_binding_migration_preserves_identity_and_open_lifecycle():
    migration = read()
    path = "omega_engine_governance/contracts/contract_canonical_definitions/math/phi1_obstruction_mass.contract.yaml"
    original = subprocess.check_output(["git", "cat-file", "blob", migration["source_commit_before_changes"] + ":" + path], cwd=ROOT)
    before = _document(original, path)
    raw = (ROOT / path).read_bytes()
    after = _document(raw, path)
    assert before["status"] == after["status"] == "mathematical_wip"
    assert before["contract_id"] == after["contract_id"]
    assert before["descriptor"] == after["descriptor"]
    assert after["descriptor"]["authority_effect"] == "none"
    manifest = json.loads((ROOT / "omega_engine_governance/contracts/documentation/omega_contracts.v1.json").read_bytes())
    row = next(r for r in manifest["unreconciled"] if r["projection"] == path)
    assert row["disposition"] == "RECONCILIATION_REQUIRED" and row["sha256"] == sha(raw)
    mass = (ROOT / "omega_engine/crates_rs/omega_functional/src/obstruction_mass.rs").read_text(encoding="utf-8")
    for name in after["rust_binding"]["required_tests"]:
        assert re.search(r"#\[test\]\s*fn\s+" + re.escape(name) + r"\(", mass)

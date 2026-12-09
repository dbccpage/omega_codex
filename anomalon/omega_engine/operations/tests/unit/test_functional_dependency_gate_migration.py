"""Custody of moving duplicate lexical checks to one Cargo-aware test owner."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/cargo_dependency_gate_migration_001/migration.json"
BINDINGS = ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def historical(path):
    return subprocess.check_output(["git", "cat-file", "blob", read()["source_commit_before_changes"] + ":" + path], cwd=ROOT)


def test_dependency_gate_migration_accounts_for_old_and_new_test_nodes():
    migration = read()
    assert migration["authority_effect"] == "None" and len(migration["moved_tests"]) == 3
    assert migration["source_commit_before_changes"] == "3101042d666165894e52eca078833256428a84b9"
    source = (ROOT / migration["implementation"]).read_text(encoding="utf-8")
    assert len(re.findall(r"#\[test\]\s*fn ", source)) == migration["source_count_delta"]["new_test_nodes"] == 10
    for row in migration["moved_tests"]:
        old_name = row["test"].rsplit("::", 1)[-1]
        assert re.search(rb"#\[test\]\s*fn " + old_name.encode() + rb"\(", historical(row["from"]))
        assert old_name not in (ROOT / row["from"]).read_text(encoding="utf-8")
        assert row["reason"] and row["to"]
        for node in row["to"]:
            assert re.search(r"#\[test\]\s*fn " + re.escape(node.rsplit("::", 1)[-1]) + r"\(", source)


def test_direct_dependency_law_identity_and_denylist_remain_unchanged():
    migration = read()
    policy = migration["historical_policy"]
    raw = (ROOT / policy).read_bytes()
    doc = _document(raw, policy)
    before = _document(historical(policy), policy)
    # Registering a real native surface legitimately extends this list; it does
    # not change the direct-package law. Native registry parity checks the list.
    before["descriptor"]["dependencies"]["contracts"] = doc["descriptor"]["dependencies"]["contracts"]
    assert before == doc
    assert doc["contract_id"] == "urn:omega:math:functional_layer_boundary:v1.0.0"
    assert doc["doctrine"]["forbidden_dependencies"] == migration["forbidden_packages"]
    assert "transitive Cargo dependency validation" in migration["open_obligations"]
    assert "Linux portability from parsing inactive target declarations" in migration["nonclaims"]


def test_current_dependency_gate_and_reclassified_sources_have_exact_file_bindings():
    paths = {
        "omega_engine/crates_rs/omega_functional/src/lib.rs",
        "omega_engine/crates_rs/tests/omega_functional/functional_boundary.rs",
        read()["implementation"],
    }
    rows = [row for row in json.loads(BINDINGS.read_bytes()) if row["source"] in paths]
    assert len(rows) == len(paths) == 3
    for row in rows:
        source = (ROOT / row["source"]).read_bytes()
        document = (ROOT / row["document"]).read_bytes()
        assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
        assert hashlib.sha256(document).hexdigest() == row["document_sha256"]
        doc = _document(document, row["document"])
        assert doc["contract_id"] == row["contract_id"] and doc["file"] == row["declared_file"]
        assert doc["authority_effect"] == "none" and doc["runtime_enforcement"] is False
        assert doc["does_not_own"]
        for marker in doc["required_substrings"]:
            assert marker.encode() in source
        for node in doc["required_tests"]:
            assert re.search(rb"#\[test\]\s*fn " + re.escape(node.rsplit("::", 1)[-1].encode()) + rb"\(", source)
        if row["source"] == read()["implementation"]:
            assert row["document"] == read()["file_contract"] and len(doc["required_tests"]) == 10
        elif row["source"].endswith("src/lib.rs"):
            assert doc["role"] == "public_module_composition" and doc["required_tests"] == []
            assert "direct_dependency_enforcement_owned_by_dependency_boundary_integration_tests" in doc["does_not_own"]

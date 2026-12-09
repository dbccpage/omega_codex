"""Exact dual-port declaration custody and independent strict-lower-bound oracle."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/dual_native_migration_001/migration.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(source, path):
    return subprocess.check_output(["git", "cat-file", "blob", source + ":" + path], cwd=ROOT)


def test_dual_declaration_restoration_preserves_exact_history_and_nonclaims():
    migration = read()
    assert migration["authority_effect"] == "None"
    declaration = migration["mathematical_declaration"]
    raw = (ROOT / declaration["source"]).read_bytes()
    assert raw == blob(declaration["restored_from"], declaration["source"])
    assert raw == (ROOT / declaration["projection"]).read_bytes()
    assert raw == blob(migration["source_commit_before_changes"], declaration["projection"])
    assert hashlib.sha256(raw).hexdigest() == declaration["sha256"]
    document = _document(raw, declaration["source"])
    assert document["contract_id"] == "urn:omega:math:dual_verification:v1.0.0"
    assert document["descriptor"]["runtime_enforcement"] is False
    assert document["descriptor"]["authority_effect"] == "none"
    assert "primal optimality" in migration["nonclaims"]


def test_exact_dual_native_file_has_scoped_binding_and_real_refusal_tests():
    migration = read()
    bindings = json.loads((ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json").read_bytes())
    rows = [row for row in bindings if row["source"] == migration["source"]]
    assert len(rows) == 1
    row = rows[0]
    assert row["document"] == migration["file_contract"]
    raw = (ROOT / row["document"]).read_bytes()
    source = (ROOT / row["source"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
    assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
    document = _document(raw, row["document"])
    assert document["contract_id"] == row["contract_id"] and document["file"] == row["declared_file"]
    assert document["authority_effect"] == "none" and document["runtime_enforcement"] is True
    assert "full_Phi1_or_ObstructionMass_certification" in document["does_not_own"]
    assert len(document["required_tests"]) == 8
    for test in document["required_tests"]:
        assert re.search(rb"#\[test\]\s*fn " + re.escape(test.rsplit("::", 1)[-1].encode()) + rb"\(", source)
    for marker in document["required_substrings"]:
        assert marker.encode() in source


def test_feasible_dual_pairing_can_be_strictly_below_the_exact_quotient_distance():
    case = read()["semantics"]["counterexample_to_optimality"]
    assert case["boundary"] == [[1], [0]]
    dual = [Fraction(n, d) for n, d in case["dual"]]
    residual = [Fraction(x) for x in case["residual"]]
    assert sum(row[0] * value for row, value in zip(case["boundary"], dual)) == 0
    assert max(map(abs, dual)) <= 1
    pairing = sum(a * b for a, b in zip(dual, residual))
    # im(B) is precisely the first axis: choose alpha=h[0]; every alpha leaves h[1].
    quotient_distance = abs(residual[1])
    assert pairing == case["accepted_lower_bound"] == 2
    assert quotient_distance == case["independent_quotient_distance"] == 4
    assert pairing < quotient_distance


def test_literal_legacy_consumers_and_legacy_source_are_preserved_without_shims():
    migration = read()
    source = migration["source_commit_before_changes"]
    legacy = migration["legacy"]
    assert (ROOT / legacy["path"]).read_bytes() == blob(source, legacy["path"])
    for needle, key in (("functional.dual_verification", "literal_absolute_importers"), ("from .dual_verification import", "literal_relative_importers")):
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", needle, source, "--", "*.py", "*.rs", "*.yml"], cwd=ROOT, capture_output=True, check=False)
        assert result.returncode == 0
        actual = [p.decode("utf-8").split(":", 1)[1] for p in result.stdout.split(b"\0") if p]
        assert actual == legacy[key]

"""Independent Decimal norm oracles and explicit approximate-port custody."""
from decimal import Decimal, localcontext
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/norms_native_migration_001/migration.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(path):
    return subprocess.check_output(["git", "cat-file", "blob", read()["source_commit_before_changes"] + ":" + path], cwd=ROOT)


def test_norm_declaration_and_legacy_implementation_remain_byte_identical():
    migration = read()
    assert migration["authority_effect"] == "None"
    declaration = migration["mathematical_declaration"]
    raw = (ROOT / declaration["source"]).read_bytes()
    assert raw == blob(declaration["source"]) == (ROOT / declaration["projection"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == declaration["sha256"]
    assert _document(raw, declaration["source"])["contract_id"] == "urn:omega:math:norms:v1.0.0"
    legacy = migration["legacy"]["path"]
    assert (ROOT / legacy).read_bytes() == blob(legacy)
    assert migration["legacy"]["unported_functions"] and migration["open_obligations"]


def test_native_lp_values_match_independent_high_precision_decimal_oracles():
    migration = read()
    native = (ROOT / migration["source"]).read_text(encoding="utf-8")
    assert len(migration["decimal_oracles"]) == 3
    for case in migration["decimal_oracles"]:
        with localcontext() as context:
            context.prec = 100
            # Convert the actual binary f64 inputs, not idealized decimal labels.
            values = [Decimal.from_float(float(x)).copy_abs() for x in case["values"]]
            p = Decimal.from_float(float(case["p"]))
            power_sum = sum((p * value.ln()).exp() for value in values)
            expected = (power_sum.ln() / p).exp()
            asserted = Decimal.from_float(float(case["native_expected_literal"]))
            assert abs(asserted / expected - 1) <= Decimal(case["relative_tolerance"])
        assert case["native_expected_literal"] in native


def test_norm_file_binding_does_not_promote_approximation_to_exact_evidence():
    migration = read()
    bindings = json.loads((ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json").read_bytes())
    rows = [row for row in bindings if row["source"] == migration["source"]]
    assert len(rows) == 1
    row = rows[0]
    assert row["document"] == migration["file_contract"]
    raw, native = (ROOT / row["document"]).read_bytes(), (ROOT / row["source"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
    assert hashlib.sha256(native).hexdigest() == row["source_sha256"]
    doc = _document(raw, row["document"])
    assert doc["contract_id"] == row["contract_id"] and doc["file"] == row["declared_file"]
    assert doc["authority_effect"] == "none" and doc["customer_claim_allowed"] is False
    assert doc["exactness"]["approximate_modes_allowed"] is True
    assert doc["exactness"]["exact_constructor_required"] is False
    assert "exact_mathematical_or_quotient_distance_certification" in doc["does_not_own"]
    assert len(doc["required_tests"]) == 9
    for node in doc["required_tests"]:
        assert re.search(rb"#\[test\]\s*fn " + re.escape(node.rsplit("::", 1)[-1].encode()) + rb"\(", native)


def test_norm_literal_importer_inventory_replays_its_before_commit():
    migration = read()
    for needle, key in (("functional.norms", "literal_absolute_importers"), ("from .norms import", "literal_relative_importers")):
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", needle, migration["source_commit_before_changes"], "--", "*.py", "*.rs", "*.yml"], cwd=ROOT, capture_output=True, check=False)
        assert result.returncode == 0
        paths = [p.decode().split(":", 1)[1] for p in result.stdout.split(b"\0") if p]
        assert paths == migration["legacy"][key]

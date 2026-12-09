"""Independent native-factory vector and exact migration-custody tests."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification import functional_factory_vectors as vectors
from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document, _only_added_dependencies

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/functional_factory_migration_001/migration.json"
BINDINGS = ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(commit, path):
    return subprocess.check_output(["git", "cat-file", "blob", commit + ":" + path], cwd=ROOT)


def test_factory_restoration_only_adds_actual_kernel_dependencies():
    declaration = read()["mathematical_declaration"]
    before = blob(declaration["historical_commit"], declaration["source"])
    assert hashlib.sha256(before).hexdigest() == declaration["historical_sha256"]
    assert subprocess.check_output(["git", "hash-object", "--stdin"], input=before, cwd=ROOT).decode().strip() == declaration["historical_blob_oid"]
    assert before == blob(read()["source_commit_before_changes"], declaration["projection"])
    after = (ROOT / declaration["source"]).read_bytes()
    assert after == (ROOT / declaration["projection"]).read_bytes()
    assert hashlib.sha256(after).hexdigest() == declaration["source_sha256"]
    old, new = _document(before, declaration["source"]), _document(after, declaration["source"])
    assert _only_added_dependencies(old, new)
    assert new["descriptor"]["dependencies"]["contracts"] == declaration["added_dependencies"]
    assert new["descriptor"]["authority_effect"] == "none"
    assert new["descriptor"]["runtime_enforcement"] is False
    assert new["descriptor"]["evidence_ceiling"] == "ShapeOnly"


def test_factory_independent_vectors_are_reproducible_and_bound_to_the_generator():
    entry = read()["independent_vectors"]
    for field in ("generator", "fixture"):
        assert hashlib.sha256((ROOT / entry[field]).read_bytes()).hexdigest() == entry[field + "_sha256"]
    assert (ROOT / entry["fixture"]).read_bytes() == vectors.render()
    fixture = vectors.generate()
    assert fixture["AuthorityEffect"] == "None"
    assert [case["name"] for case in fixture["cases"]] == ["phi1", "gamma2"]
    expected_values = [12, 1]
    for case, expected in zip(fixture["cases"], expected_values):
        record = case["expected_record"]
        assert record["values"] == vectors.vector([expected])
        assert record["authority_effect"] == "None"
        assert record["solver_refs"] == record["observable_refs"] == []
        assert record["input_hash"] == vectors.commitment("input", case["input"])
        assert record["config_hash"] == vectors.commitment(case["name"] + "-config", case["configuration"])
        assert all(len(record[field]) == 32 for field in ("input_hash", "config_hash", "output_hash"))


def test_factory_vector_encoding_and_cli_check_fail_on_stale_content(tmp_path):
    assert vectors.wire_integer(0) == [0, []]
    assert vectors.wire_integer(-(2**32 + 3)) == [-1, [3, 1]]
    assert vectors.wire_rational(-2) == [[-1, [2]], [1, [1]]]
    assert vectors.commitment("input", [1, 2]) != vectors.commitment("output", [1, 2])
    assert vectors.commitment("ab", "c") != vectors.commitment("a", "bc")
    path = tmp_path / "vectors.json"
    path.write_bytes(vectors.render())
    assert vectors.main(["--check", "--output", str(path)]) == 0
    case = json.loads(path.read_bytes())
    case["cases"][0]["expected_record"]["values"] = vectors.vector([18])
    path.write_text(json.dumps(case), encoding="utf-8")
    import pytest
    with pytest.raises(SystemExit) as error:
        vectors.main(["--check", "--output", str(path)])
    assert error.value.code == 1


def test_factory_file_binding_covers_every_actual_native_test_and_narrow_nonclaims():
    migration = read()
    rows = [row for row in json.loads(BINDINGS.read_bytes()) if row["source"] == migration["source"]]
    assert len(rows) == 1
    row = rows[0]
    source, raw = (ROOT / row["source"]).read_bytes(), (ROOT / row["document"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
    assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
    contract = _document(raw, row["document"])
    assert row["document"] == migration["file_contract"]
    assert contract["contract_id"] == row["contract_id"] and contract["file"] == row["declared_file"]
    assert contract["authority_effect"] == "none" and contract["runtime_enforcement"] is True
    assert contract["customer_claim_allowed"] is False
    assert "actor_licensing_or_native_binary_or_carrier_authentication" in contract["does_not_own"]
    actual = re.findall(rb"#\[test\]\s*fn\s+(\w+)\s*\(", source)
    declared = [name.rsplit("::", 1)[-1].encode() for name in contract["required_tests"]]
    assert sorted(actual) == sorted(declared)
    assert len(declared) == len(set(declared)) == 13
    assert source.count(b"~~~compile_fail") == 3
    for marker in contract["required_substrings"]:
        assert marker.encode() in source


def test_factory_legacy_variants_and_literal_census_do_not_claim_api_migration():
    migration = read()
    old, legacy = migration["source_commit_before_changes"], migration["legacy"]
    assert legacy["disposition"] == "RETAIN_UNCHANGED_PENDING_CALLER_MIGRATION"
    for variant in legacy["variants"]:
        assert blob(old, variant["path"]) == (ROOT / variant["path"]).read_bytes()
        assert variant["semantic_mismatch"]
    for row in legacy["literal_census"]:
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", row["query"], old, "--", "*.py"], cwd=ROOT, capture_output=True)
        assert result.returncode in (0, 1)
        assert [p.decode().split(":", 1)[1] for p in result.stdout.split(b"\x00") if p] == row["hits"]
    assert {item["disposition"] for item in migration["architecture_findings"]} == {"REPAIR_REQUIRED", "RETAIN_INWARD_DEPENDENCY"}
    assert migration["authority_effect"] == "None" and migration["open_obligations"]

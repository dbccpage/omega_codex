"""Independent finite Gamma2 arithmetic and exact migration custody."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/gamma2_admission_migration_001/migration.json"
BINDINGS = ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(commit, path):
    return subprocess.check_output(["git", "cat-file", "blob", commit + ":" + path], cwd=ROOT)


def literal_matches(commit, needle):
    result = subprocess.run(
        ["git", "grep", "-l", "-z", "-F", needle, commit, "--", "*.py"],
        cwd=ROOT, capture_output=True, check=False,
    )
    assert result.returncode in (0, 1)
    return [entry.decode().split(":", 1)[1] for entry in result.stdout.split(b"\0") if entry]


def dot(left, right):
    assert len(left) == len(right)
    return sum((Fraction(a) * Fraction(b) for a, b in zip(left, right)), Fraction(0))


def test_gamma2_rational_example_has_an_independent_chain_and_shift_calculation():
    case = read()["independent_case"]
    d0, d1, h = case["d0"], case["d1"], case["residual"]
    assert len(d0) == case["c1_dim"] and len(d1) == case["c2_dim"]
    assert all(len(row) == case["c0_dim"] for row in d0)
    assert all(len(row) == case["c1_dim"] for row in d1)
    columns = list(zip(*d0))
    assert [[dot(row, column) for column in columns] for row in d1] == [[0]]
    coboundary = [dot(row, h) for row in d1]
    assert coboundary == case["coboundary"]
    assert sum(abs(value) for value in coboundary) == case["value"] == 1
    assert [dot(row, [4]) for row in d0] == case["shift"]
    shifted = [a + b for a, b in zip(h, case["shift"])]
    assert shifted == case["shifted_residual"] and shifted != h
    assert sum(abs(dot(row, shifted)) for row in d1) == case["shifted_value"] == 1


def test_gamma2_binding_reaches_every_current_local_unit_test_and_narrow_nonclaims():
    migration = read()
    rows = [row for row in json.loads(BINDINGS.read_bytes()) if row["source"] == migration["source"]]
    assert len(rows) == 1
    row = rows[0]
    assert row["document"] == migration["file_contract"]
    raw, source = (ROOT / row["document"]).read_bytes(), (ROOT / row["source"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
    assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
    contract = _document(raw, row["document"])
    assert contract["contract_id"] == row["contract_id"] and contract["file"] == row["declared_file"]
    assert contract["authority_effect"] == "none" and contract["runtime_enforcement"] is True
    assert contract["customer_claim_allowed"] is False
    assert "untrusted_Gamma2Artifact_claim_or_hash_authentication" in contract["does_not_own"]
    assert "request_size_or_integer_bit_size_limits" in contract["does_not_own"]
    declared = [node.rsplit("::", 1)[-1] for node in contract["required_tests"]]
    actual = re.findall(rb"#\[test\]\s*fn\s+(\w+)\s*\(", source)
    assert sorted(declared) == sorted(node.decode() for node in actual)
    assert len(declared) == len(set(declared)) == 22
    for marker in contract["required_substrings"]:
        assert marker.encode() in source


def test_gamma2_legacy_literal_census_is_pinned_and_not_false_migration_credit():
    migration = read()
    old, legacy = migration["source_commit_before_changes"], migration["legacy"]
    assert blob(old, legacy["path"]) == (ROOT / legacy["path"]).read_bytes()
    assert literal_matches(old, legacy["literal_query"]) == legacy["literal_hits"]
    assert literal_matches(old, legacy["relative_query"]) == legacy["relative_hits"]
    assert legacy["disposition"] == "RETAIN_UNCHANGED_PENDING_CALLER_MIGRATION"
    assert migration["authority_effect"] == "None" and migration["open_obligations"]


def test_gamma2_unreconciled_definitions_are_preserved_not_relabelled_as_enforced():
    migration = read()
    for entry in migration["unreconciled_declarations"]:
        original = blob(migration["source_commit_before_changes"], entry["path"])
        assert original == (ROOT / entry["path"]).read_bytes()
        document = _document(original, entry["path"])
        assert document["status"] == entry["status"]
        assert entry["disposition"] == "RECONCILIATION_REQUIRED"
        if entry["kind"] == "inert_file_contract":
            assert document["runtime_enforcement"] is False and document["required_tests"] == []


def test_gamma2_population_delta_and_replaced_vacuity_are_exact_git_facts():
    migration = read()
    before = blob(migration["source_commit_before_changes"], migration["source"])
    after = (ROOT / migration["source"]).read_bytes()
    pattern = rb"#\[test\]\s*fn\s+(\w+)\s*\("
    old_nodes, new_nodes = set(re.findall(pattern, before)), set(re.findall(pattern, after))
    delta = migration["population_delta"]
    assert len(new_nodes) - len(old_nodes) == delta["native_unit_tests"] == 9
    assert old_nodes - new_nodes == {b"test_gamma2_certificate_requires_exactness_artifact"}
    assert b"untrusted_artifact_claim_cannot_replace_exact_gamma2_recomputation" in new_nodes
    assert len(old_nodes - new_nodes) == delta["replaced_vacuous_test_nodes"] == 1
    assert after.count(b"```compile_fail") - before.count(b"```compile_fail") == delta["documentation_witnesses"] == 2

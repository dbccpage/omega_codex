"""Independent quotient-axis arithmetic and exact dependency-change custody."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess

from anomalon.omega_engine.operations.use_cases.verification.omega_contract_projections import _document, _only_added_dependencies

ROOT = Path(__file__).resolve().parents[5]
MIGRATION = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/l1_native_migration_001/migration.json"


def read():
    return json.loads(MIGRATION.read_bytes())


def blob(commit, path):
    return subprocess.check_output(["git", "cat-file", "blob", commit + ":" + path], cwd=ROOT)


def test_l1_restoration_changes_only_the_explicit_Phi1_dependency():
    migration = read()
    declaration = migration["mathematical_declaration"]
    before = blob(declaration["historical_commit"], declaration["source"])
    assert hashlib.sha256(before).hexdigest() == declaration["historical_sha256"]
    assert subprocess.check_output(["git", "hash-object", "--stdin"], input=before, cwd=ROOT).decode().strip() == declaration["historical_blob_oid"]
    assert before == blob(migration["source_commit_before_changes"], declaration["projection"])
    after = (ROOT / declaration["source"]).read_bytes()
    assert after == (ROOT / declaration["projection"]).read_bytes()
    assert hashlib.sha256(after).hexdigest() == declaration["source_sha256"]
    old, new = _document(before, declaration["source"]), _document(after, declaration["source"])
    assert _only_added_dependencies(old, new)
    assert old["descriptor"]["dependencies"]["contracts"] == []
    assert new["descriptor"]["dependencies"]["contracts"] == declaration["added_dependencies"]
    assert new["descriptor"]["authority_effect"] == "none" and new["descriptor"]["runtime_enforcement"] is False
    assert new["descriptor"]["evidence_ceiling"] == "ShapeOnly"


def test_axis_quotient_values_have_independent_exact_primal_and_dual_bounds():
    axis = read()["independent_axis"]
    assert axis["boundary"] == [[1], [0]] and axis["weights"] == [2, 3]
    for case in axis["cases"]:
        x, y = Fraction(case["x"]), Fraction(case["y"])
        alpha = x
        residual = [x - alpha, y]
        weights = [Fraction(2), Fraction(3)]
        dual = [Fraction(0), Fraction(3) * ((y > 0) - (y < 0))]
        assert dual[0] == 0  # B^T dual = 0
        assert all(abs(a) <= b for a, b in zip(dual, weights))
        primal = sum(w * abs(v) for w, v in zip(weights, residual))
        pairing = dual[0] * x + dual[1] * y
        assert primal == pairing == 3 * abs(y) == case["expected_quotient"]
        raw = 2 * abs(x) + 3 * abs(y)
        assert raw == case["raw_mass"] and raw != primal


def test_l1_source_binding_requires_real_tests_and_does_not_own_authority():
    migration = read()
    bindings = json.loads((ROOT / "omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json").read_bytes())
    rows = [r for r in bindings if r["source"] == migration["source"]]
    assert len(rows) == 1 and rows[0]["document"] == migration["file_contract"]
    row = rows[0]
    raw, source = (ROOT / row["document"]).read_bytes(), (ROOT / row["source"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["document_sha256"]
    assert hashlib.sha256(source).hexdigest() == row["source_sha256"]
    doc = _document(raw, row["document"])
    assert doc["contract_id"] == row["contract_id"] and doc["file"] == row["declared_file"]
    assert doc["authority_effect"] == "none" and doc["customer_claim_allowed"] is False
    assert doc["exactness"]["approximate_modes_allowed"] is False
    assert "actor_authority_or_task_completion" in doc["does_not_own"]
    assert len(doc["required_tests"]) == 10
    for node in doc["required_tests"]:
        assert re.search(rb"#\[test\]\s*fn " + re.escape(node.rsplit("::", 1)[-1].encode()) + rb"\(", source)


def test_legacy_raw_norm_and_literal_consumers_remain_explicitly_unmigrated():
    migration = read()
    legacy, commit = migration["legacy"], migration["source_commit_before_changes"]
    assert (ROOT / legacy["path"]).read_bytes() == blob(commit, legacy["path"])
    assert "raw unminimized" in legacy["semantic_mismatch"]
    for needle, expected in (("functional.l1_seminorm", legacy["literal_absolute_importers"]), ("from .l1_seminorm import", [r["caller"] for r in legacy["relative_name_matches"]])):
        result = subprocess.run(["git", "grep", "-l", "-z", "-F", needle, commit, "--", "*.py"], cwd=ROOT, capture_output=True, check=False)
        assert result.returncode in (0, 1)
        assert [x.decode().split(":", 1)[1] for x in result.stdout.split(b"\0") if x] == expected
    same_package = [r["caller"] for r in legacy["relative_name_matches"] if r["resolved_source"] == legacy["path"]]
    for row in legacy["relative_name_matches"]:
        resolved = (Path(row["caller"]).parent / "l1_seminorm.py").as_posix()
        assert resolved == row["resolved_source"] and resolved != legacy["path"]
        raw = blob(commit, resolved)
        assert raw == (ROOT / resolved).read_bytes()
        assert subprocess.check_output(["git", "hash-object", "--stdin"], input=raw, cwd=ROOT).decode().strip() == row["baseline_blob_oid"]
    assert same_package == legacy["literal_relative_importers"]
    assert migration["authority_effect"] == "None" and migration["open_obligations"]

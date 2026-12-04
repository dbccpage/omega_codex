"""Review findings veto old green flags; association is not execution evidence.

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import hashlib
import io
import shutil
import tarfile
from pathlib import Path

import pytest

from omega_integrity.review_assessments import (
    ARCHIVE_ENTRY_PREFIX, BINDINGS_PATH, EXPECTED_REVIEW_STEPS, REVIEW_PATH, ReviewAssessmentError,
    _verify_archive_contents, check_review_step, load_review, validate_current_bindings,
)
from omega_integrity.receipt_dag import validate_all_experiment_receipts
from omega_integrity.work_program import Status, WorkProgramError, evaluate, load_program, ready_steps

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture
def reviewed_root(tmp_path):
    (tmp_path / "evidence").mkdir()
    shutil.copy2(ROOT / REVIEW_PATH, tmp_path / REVIEW_PATH)
    shutil.copy2(ROOT / BINDINGS_PATH, tmp_path / BINDINGS_PATH)
    for folder in ("experiments", "src", "omega_integrity", "proof", "evidence/reviewed", "evidence/historical"):
        shutil.copytree(ROOT / folder, tmp_path / folder, ignore=shutil.ignore_patterns("__pycache__"))
    for name in ("rh_execute.py", "rh_program.py", "rh_work_program.yaml"):
        shutil.copy2(ROOT / name, tmp_path / name)
    return tmp_path


def test_historical_receipt_census_and_hashes_are_complete():
    review = load_review(ROOT)
    assert review["reviewed_commit"] == "7086b91d3e24322252e9842b5468eb361cabed84"
    assert set(review["historical_receipts"]) == {
        p.relative_to(ROOT).as_posix()
        for p in (ROOT / "experiments").glob("exp_*_result.json")
    }


def test_changed_incoming_current_payload_is_refused_and_restores(reviewed_root):
    target = next((reviewed_root / "experiments").glob("*_result.json"))
    original = target.read_bytes()
    target.write_bytes(original + b" ")
    with pytest.raises(ReviewAssessmentError, match="REVIEW_CURRENT_RECEIPT_CHANGED"):
        load_review(reviewed_root)
    target.write_bytes(original)
    load_review(reviewed_root)


def test_original_archive_byte_tamper_is_refused_and_restores(reviewed_root):
    data = json.loads((reviewed_root / REVIEW_PATH).read_text())
    path = reviewed_root / data["historical_archive"]["path"]
    original = path.read_bytes()
    path.write_bytes(original + b" ")
    with pytest.raises(ReviewAssessmentError, match="HISTORICAL_ARCHIVE_CHANGED.*pr204_7086_results.tar"):
        load_review(reviewed_root)
    path.write_bytes(original)
    load_review(reviewed_root)


def test_original_archive_entry_digest_is_checked_independently(reviewed_root):
    path = reviewed_root / REVIEW_PATH
    original = path.read_bytes()
    data = json.loads(original)
    relative = next(iter(data["historical_receipts"]))
    data["historical_receipts"][relative] = "0" * 64
    path.write_text(json.dumps(data))
    with pytest.raises(ReviewAssessmentError, match=f"HISTORICAL_ARCHIVE_ENTRY_CHANGED: {ARCHIVE_ENTRY_PREFIX}{relative}"):
        load_review(reviewed_root)
    path.write_bytes(original)
    load_review(reviewed_root)


def _archive_bytes(entries):
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w") as archive:
        for name, content, kind in entries:
            entry = tarfile.TarInfo(name)
            entry.type = kind
            if kind == tarfile.REGTYPE:
                entry.size = len(content)
                archive.addfile(entry, io.BytesIO(content))
            else:
                entry.linkname = "../../outside"
                archive.addfile(entry)
    return stream.getvalue()


@pytest.mark.parametrize("mutation,error", [
    ("missing", "HISTORICAL_ARCHIVE_CENSUS"),
    ("extra", "HISTORICAL_ARCHIVE_CENSUS"),
    ("duplicate", "HISTORICAL_ARCHIVE_DUPLICATE_ENTRY"),
    ("changed", "HISTORICAL_ARCHIVE_ENTRY_CHANGED"),
    ("link", "HISTORICAL_ARCHIVE_MEMBER_TYPE"),
    ("escape", "HISTORICAL_ARCHIVE_CENSUS"),
])
def test_archive_members_fail_closed_without_extraction_and_recover(mutation, error):
    relative = "experiments/exp_c001_fixture_result.json"
    name = ARCHIVE_ENTRY_PREFIX + relative
    good = [(name, b"{}", tarfile.REGTYPE)]
    bindings = {relative: hashlib.sha256(b"{}").hexdigest()}

    def verify(entries):
        with tarfile.open(fileobj=io.BytesIO(_archive_bytes(entries)), mode="r:") as archive:
            _verify_archive_contents(archive, bindings, ARCHIVE_ENTRY_PREFIX)

    verify(good)
    if mutation == "missing":
        bad = []
    elif mutation == "extra":
        bad = good + [(ARCHIVE_ENTRY_PREFIX + "probe_absent", b"{}", tarfile.REGTYPE)]
    elif mutation == "duplicate":
        bad = good + good
    elif mutation == "changed":
        bad = [(name, b"{\"tampered\":true}", tarfile.REGTYPE)]
    elif mutation == "link":
        bad = [(name, b"", tarfile.SYMTYPE)]
    else:
        bad = [("../../outside", b"{}", tarfile.REGTYPE)]
    with pytest.raises(ReviewAssessmentError, match=error):
        verify(bad)
    verify(good)


@pytest.mark.parametrize("mutation", ["missing", "wrong_commit", "missing_receipt", "extra_receipt"])
def test_incoming_snapshot_custody_is_required_and_recovers(reviewed_root, mutation):
    path = reviewed_root / REVIEW_PATH
    original = path.read_bytes()
    data = json.loads(original)
    if mutation == "missing":
        del data["current_snapshot"]
    elif mutation == "wrong_commit":
        data["current_snapshot"]["commit"] = "0" * 40
    elif mutation == "missing_receipt":
        data["current_snapshot"]["receipts"].pop(next(iter(data["current_snapshot"]["receipts"])))
    else:
        data["current_snapshot"]["receipts"]["probe_absent"] = "0" * 64
    path.write_text(json.dumps(data))
    with pytest.raises(ReviewAssessmentError, match="REVIEW_INCOMING_SNAPSHOT|REVIEW_CURRENT_RECEIPT_CENSUS"):
        load_review(reviewed_root)
    path.write_bytes(original)
    load_review(reviewed_root)


@pytest.mark.parametrize("mutation", ["missing", "extra", "empty", "malformed", "duplicate", "missing_step"])
def test_review_assessments_fail_closed(reviewed_root, mutation):
    path = reviewed_root / REVIEW_PATH
    data = json.loads(path.read_text())
    if mutation == "missing":
        path.unlink()
    elif mutation == "extra":
        (reviewed_root / "experiments" / "exp_c999_probe_result.json").write_text("{}")
    elif mutation == "empty":
        data["historical_receipts"] = {}
        path.write_text(json.dumps(data))
    elif mutation == "malformed":
        path.write_text("{")
    elif mutation == "duplicate":
        path.write_text('{"schema_version":1,"schema_version":1}')
    else:
        data["steps"].pop("CP-09")
        path.write_text(json.dumps(data))
    with pytest.raises(ReviewAssessmentError):
        check_review_step(reviewed_root, "CP-09")


def test_every_assessment_is_consumed_without_replacing_original_requirements():
    review = load_review(ROOT)
    # Independent literal population: deleting a row and its consumer together
    # must not cancel out on both sides of the coverage assertion.
    expected = {"CP-04a", "CP-08", "CP-02", "CP-03", "CP-04b", "CP-04c", "CP-06",
                "CP-09", "RH-CERT-LADDER", "RH-LEAN-ELEMENTARY", "RH-TERMINAL-VERDICT"}
    assert set(review["steps"]) == EXPECTED_REVIEW_STEPS == expected
    steps = {step["id"]: step for step in load_program(ROOT)}
    for step_id in review["steps"]:
        acceptance = steps[step_id]["acceptance"]
        assert {"kind": "review_assessment", "step": step_id} in acceptance
        assert any(pred["kind"] != "review_assessment" for pred in acceptance)
    states = {state.id: state for state in evaluate(ROOT)}
    for step_id in ("CP-03", "CP-06", "CP-09", "RH-CERT-LADDER", "RH-LEAN-ELEMENTARY", "RH-TERMINAL-VERDICT"):
        assert states[step_id].status is not Status.DONE


def test_hash_association_never_claims_replay():
    associations = validate_all_experiment_receipts(ROOT)
    assert associations
    assert all(row["execution_verified"] is False for row in associations.values())
    assert all(row["association_kind"] == "CURRENT_FILES_NOT_PRODUCER_PROVENANCE"
               for row in associations.values())


@pytest.mark.parametrize("relative,label", [
    ("evidence/reviewed/exp_c047_g_side_topology_result.json", "OUTPUT"),
    ("experiments/exp_c047_g_side_topology.py", "SOURCE"),
    ("proof/t_continuity_modulus.md", "PROOF"),
])
def test_assessed_current_payload_source_and_proof_changes_fail_and_restore(reviewed_root, relative, label):
    load_review(reviewed_root)
    target = reviewed_root / relative
    original = target.read_bytes()
    target.write_bytes(original + b" ")
    with pytest.raises(ReviewAssessmentError, match=f"REVIEW_{label}_CHANGED: {relative}"):
        check_review_step(reviewed_root, "CP-04b")
    target.write_bytes(original)
    load_review(reviewed_root)


@pytest.mark.parametrize("population,label", [
    ("source_sha256_lf", "SOURCE"), ("proof_sha256_lf", "PROOF"), ("output_sha256", "OUTPUT"),
])
@pytest.mark.parametrize("mutation", ["missing", "extra", "empty"])
def test_current_binding_population_fails_and_recovers(reviewed_root, population, label, mutation):
    path = reviewed_root / BINDINGS_PATH
    original = path.read_bytes()
    data = json.loads(original)
    if mutation == "missing":
        data[population].pop(next(iter(data[population])))
    elif mutation == "extra":
        data[population]["probe_absent"] = "0" * 64
    else:
        data[population] = {}
    path.write_text(json.dumps(data))
    with pytest.raises(ReviewAssessmentError, match=f"REVIEW_{label}_CENSUS"):
        validate_current_bindings(reviewed_root)
    path.write_bytes(original)
    validate_current_bindings(reviewed_root)


def test_deleted_output_and_binding_do_not_cancel_each_other(reviewed_root):
    relative = "evidence/reviewed/exp_c047_g_side_topology_result.json"
    target, manifest = reviewed_root / relative, reviewed_root / BINDINGS_PATH
    original_output, original_manifest = target.read_bytes(), manifest.read_bytes()
    data = json.loads(original_manifest)
    del data["output_sha256"][relative]
    target.unlink()
    manifest.write_text(json.dumps(data))
    with pytest.raises(ReviewAssessmentError, match="REVIEW_REQUIRED_OUTPUTS.*exp_c047"):
        load_review(reviewed_root)
    target.write_bytes(original_output)
    manifest.write_bytes(original_manifest)
    load_review(reviewed_root)


def test_deleted_assessment_and_program_predicate_are_independently_refused(reviewed_root):
    import yaml
    assessment = reviewed_root / REVIEW_PATH
    program = reviewed_root / "rh_work_program.yaml"
    original_assessment, original_program = assessment.read_bytes(), program.read_bytes()
    data = json.loads(original_assessment)
    del data["steps"]["CP-09"]
    steps = yaml.safe_load(original_program)
    row = next(s for s in steps["steps"] if s["id"] == "CP-09")
    row["acceptance"] = [p for p in row["acceptance"] if p["kind"] != "review_assessment"]
    assessment.write_text(json.dumps(data))
    program.write_text(json.dumps(steps))
    with pytest.raises(ReviewAssessmentError, match="REVIEW_STEP_CENSUS.*CP-09"):
        load_review(reviewed_root)
    with pytest.raises(WorkProgramError, match="REQUIRED_REVIEW_PREDICATE: CP-09"):
        load_program(reviewed_root)
    assessment.write_bytes(original_assessment)
    program.write_bytes(original_program)
    load_review(reviewed_root)
    load_program(reviewed_root)


@pytest.mark.parametrize("mutation", ["missing_step", "wrong_step", "duplicate", "review_only"])
def test_live_program_cannot_drop_or_replace_required_review_predicates(reviewed_root, mutation):
    import yaml
    path = reviewed_root / "rh_work_program.yaml"
    original = path.read_bytes()
    data = yaml.safe_load(original)
    row = next(s for s in data["steps"] if s["id"] == "CP-09")
    predicate = next(p for p in row["acceptance"] if p["kind"] == "review_assessment")
    if mutation == "missing_step":
        data["steps"].remove(row)
    elif mutation == "wrong_step":
        predicate["step"] = "CP-04b"
    elif mutation == "duplicate":
        row["acceptance"].append(dict(predicate))
    else:
        row["acceptance"] = [predicate]
    path.write_text(json.dumps(data))
    with pytest.raises(WorkProgramError, match="MISSING_REVIEWED_STEPS|REQUIRED_REVIEW_PREDICATE|REVIEW_REPLACES_ACCEPTANCE"):
        load_program(reviewed_root)
    path.write_bytes(original)
    load_program(reviewed_root)


@pytest.mark.parametrize("reverse", [False, True])
def test_dependency_regression_blocks_existing_downstream_receipt(tmp_path, reverse):
    steps = [
        {"id": "A", "title": "prerequisite", "packet": "P", "needs": [],
         "acceptance": [{"kind": "receipt_field", "path": "source.json", "pointer": "valid", "op": "eq", "value": True}]},
        {"id": "B", "title": "derived", "packet": "P", "needs": ["A"],
         "acceptance": [{"kind": "receipt_exists", "path": "derived.json"}]},
    ]
    if reverse:
        steps.reverse()
    # JSON is a YAML subset; no fixture-specific YAML parser path.
    (tmp_path / "rh_work_program.yaml").write_text(json.dumps({"steps": steps}))
    (tmp_path / "source.json").write_text('{"valid":true}')
    (tmp_path / "derived.json").write_text("{}")
    assert all(s.status is Status.DONE for s in evaluate(tmp_path, consult_authority=False))
    (tmp_path / "source.json").write_text('{"valid":false}')
    states = {s.id: s for s in evaluate(tmp_path, consult_authority=False)}
    assert states["A"].status is Status.FAILED_ACCEPTANCE
    assert states["B"].status is Status.BLOCKED_BY_DEPS
    assert [s.id for s in ready_steps(states.values())] == ["A"]
    (tmp_path / "source.json").write_text('{"valid":true}')
    assert all(s.status is Status.DONE for s in evaluate(tmp_path, consult_authority=False))

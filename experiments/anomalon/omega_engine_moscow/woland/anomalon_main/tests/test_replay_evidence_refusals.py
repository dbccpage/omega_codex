"""Replay refuses when retained bout evidence is altered or deleted.

Review finding (2026-11-17, anomalon 412505bf): ``verify_bout_replay`` never read
``round_N/oracle_receipt.json`` or compared ``oracle_receipt_sha256``, so it reported
``all_digests_matched`` and ``all_oracles_reproduced`` after the receipt was rewritten
or deleted. The headstone check compared only the candidate payload digest.

Each test produces a real two-round bout through ``MultiRoundCritiqueService`` (round 1
rejected and buried, round 2 accepted), changes exactly one retained item, and
requires one named refusal. Retained evidence, its binding, and fresh-run agreement
refuse with different codes.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import shutil
from collections.abc import Callable
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.evidence import sha256_ref
from omega_engine_woland.infrastructure.diff_oracle import DiffOracleCandidateChecker
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.replay import verify_bout_replay
from omega_engine_woland.tests.test_critique_loop_replay import ScriptedModelProposer
from omega_engine_woland.use_cases.multi_round_critique_service import MultiRoundCritiqueService

BASE = "class Calc:\n    def add(self, a: int, b: int) -> int:\n        return a + b\n"
TEST = (
    "from domain.calc import Calc\n"
    "def test_add():\n    assert Calc().add(2, 3) == 5\n"
    "def test_sub():\n    assert Calc().sub(7, 4) == 3\n"
)
WRONG = BASE + "    def sub(self, a: int, b: int) -> int:\n        return b - a\n"
RIGHT = BASE + "    def sub(self, a: int, b: int) -> int:\n        return a - b\n"


@pytest.fixture(scope="module")
def produced(tmp_path_factory: pytest.TempPathFactory) -> Path:
    root = tmp_path_factory.mktemp("bout")
    workspace = root / "workspace"
    (workspace / "domain").mkdir(parents=True)
    (workspace / "tests").mkdir()
    base = workspace / "domain" / "calc.py"
    test = workspace / "tests" / "test_calc.py"
    base.write_text(BASE, encoding="utf-8")
    test.write_text(TEST, encoding="utf-8")
    service = MultiRoundCritiqueService(
        model_port=ScriptedModelProposer(WRONG, RIGHT),
        oracle=DiffOracleCandidateChecker(),
        max_rounds=3,
        native_support=DefaultNativeOperationPort(),
    )
    outcome = service.execute_critique_loop(
        run_key="replay_refusals_001",
        objective="Add Calc.sub",
        base_file_path=base,
        test_file_path=test,
        workspace_dir=workspace,
        output_dir=root / "_intelligence" / "_woland",
        model_name="mock-dialogue-model",
    ).unwrap()
    assert outcome.terminal_status == "ACCEPTED" and outcome.rounds_executed == 2
    return root


@pytest.fixture
def bout(produced: Path, tmp_path: Path) -> Path:
    """A fresh copy of the produced bout whose manifest paths point into the copy."""
    copy = tmp_path / "bout"
    shutil.copytree(produced, copy)
    run_dir = next((copy / "_intelligence" / "_woland").rglob("manifest.json")).parent
    manifest = json.loads((run_dir / "manifest.json").read_text("utf-8"))
    for key in ("base_file", "test_file"):
        manifest[key]["path"] = manifest[key]["path"].replace(str(produced), str(copy))
    (run_dir / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
    return run_dir


def _edit_json(path: Path, change: Callable[[dict], None]) -> None:
    data = json.loads(path.read_text("utf-8"))
    change(data)
    path.write_text(json.dumps(data, sort_keys=True), encoding="utf-8")


def _manifest(run_dir: Path, change: Callable[[dict], None]) -> None:
    _edit_json(run_dir / "manifest.json", change)


def _receipt_with(run_dir: Path, round_index: int, field: str, value: object) -> None:
    """Rewrite one receipt field and re-pin the manifest digest, so only the binding is wrong."""
    path = run_dir / f"round_{round_index}" / "oracle_receipt.json"
    data = json.loads(path.read_bytes())
    data[field] = value
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode("utf-8")
    path.write_bytes(raw)

    def repin(manifest: dict) -> None:
        manifest["rounds"][round_index - 1]["oracle_receipt_sha256"] = sha256_ref(raw)

    _manifest(run_dir, repin)


def _headstones(run_dir: Path) -> list[Path]:
    copies = [run_dir / "round_1" / "headstone.json"]
    copies += list((run_dir.parent.parent).rglob("cemetery/*.headstone.json"))
    return [path for path in copies if path.is_file()]


def _refusal(run_dir: Path) -> str:
    result = verify_bout_replay(run_dir)
    assert result.is_err, "replay accepted altered evidence"
    return result.unwrap_err().code


def test_untouched_bout_replays(bout: Path) -> None:
    report = verify_bout_replay(bout).unwrap()
    assert report.rounds_verified == 2 and report.cemetery_verified
    steps = "\n".join(report.verified_steps)
    for index in (1, 2):
        assert f"Round {index} retained oracle receipt verified" in steps
        assert f"Round {index} fresh checker run agrees" in steps


# (a) retained evidence


@pytest.mark.parametrize("round_index", [1, 2])
def test_deleted_oracle_receipt_refuses(bout: Path, round_index: int) -> None:
    (bout / f"round_{round_index}" / "oracle_receipt.json").unlink()
    assert _refusal(bout) == "ORACLE_RECEIPT_MISSING"


@pytest.mark.parametrize("round_index", [1, 2])
def test_rewritten_oracle_receipt_refuses(bout: Path, round_index: int) -> None:
    (bout / f"round_{round_index}" / "oracle_receipt.json").write_bytes(b"not JSON")
    assert _refusal(bout) == "ORACLE_RECEIPT_DIGEST_MISMATCH"


def test_manifest_without_receipt_digest_refuses(bout: Path) -> None:
    _manifest(bout, lambda m: m["rounds"][0].pop("oracle_receipt_sha256"))
    assert _refusal(bout) == "ORACLE_RECEIPT_REF_MISSING"


def test_corrupt_receipt_with_matching_digest_refuses(bout: Path) -> None:
    raw = b"\xff not utf-8"
    (bout / "round_2" / "oracle_receipt.json").write_bytes(raw)
    _manifest(bout, lambda m: m["rounds"][1].update(oracle_receipt_sha256=sha256_ref(raw)))
    assert _refusal(bout) == "ORACLE_RECEIPT_CORRUPT"


# (b) binding to candidate, checker, task and verdict


@pytest.mark.parametrize(
    ("field", "value"),
    [
        ("candidate_id", "cand_other"),
        ("candidate_content_sha256", "sha256:" + "1" * 64),
        ("checker_id", "some_other_checker"),
        ("schema_version", "omega.woland.diff-oracle-check.v999"),
        ("authority_effect", "Execute"),
        ("run_key", "another_run"),
        ("base_file_sha256", "sha256:" + "2" * 64),
        ("diff_sha256", "sha256:" + "3" * 64),
        ("verdict", "REJECTED"),
    ],
)
def test_receipt_bound_to_other_terms_refuses(bout: Path, field: str, value: str) -> None:
    _receipt_with(bout, 2, field, value)
    assert _refusal(bout) == "ORACLE_RECEIPT_BINDING_MISMATCH"


def test_killed_status_contradicting_verdict_refuses(bout: Path) -> None:
    _manifest(bout, lambda m: m["rounds"][1].update(killed=True))
    assert _refusal(bout) == "KILLED_STATUS_CONTRADICTS_VERDICT"


def test_rejected_round_marked_alive_refuses(bout: Path) -> None:
    _manifest(bout, lambda m: m["rounds"][0].update(killed=False))
    assert _refusal(bout) == "KILLED_STATUS_CONTRADICTS_VERDICT"


# (c) fresh-run agreement, separate from (a) and (b)


def test_fresh_run_disagreeing_with_consistent_evidence_refuses(bout: Path) -> None:
    """Evidence and manifest agree on ACCEPTED for round 1; the fresh run says REJECTED."""
    _receipt_with(bout, 1, "verdict", "ACCEPTED")
    _receipt_with(bout, 1, "test_exit_code", 0)
    _manifest(bout, lambda m: m["rounds"][0].update(
        oracle_verdict="ACCEPTED", killed=False, headstone_file=None))
    assert _refusal(bout) == "ORACLE_VERDICT_DISCREPANCY"


def test_fresh_run_for_another_candidate_refuses(bout: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    original = DiffOracleCandidateChecker.check_candidate

    def misbound(self, **kwargs):
        checked = original(self, **kwargs).unwrap()
        return Ok(replace(checked, candidate_id="cand_elsewhere"))

    monkeypatch.setattr(DiffOracleCandidateChecker, "check_candidate", misbound)
    assert _refusal(bout) == "ORACLE_FRESH_RUN_UNBOUND"


# cemetery: cause and evidence


@pytest.mark.parametrize(
    ("field", "value", "code"),
    [
        ("cause_of_death", "ORACLE_REJECTED: something else", "HEADSTONE_BINDING_MISMATCH"),
        ("evidence_refs", ["sha256:" + "3" * 64], "HEADSTONE_BINDING_MISMATCH"),
        ("candidate_id", "cand_2", "HEADSTONE_BINDING_MISMATCH"),
        ("round_index", 2, "HEADSTONE_BINDING_MISMATCH"),
        ("run_key", "another_run", "HEADSTONE_BINDING_MISMATCH"),
        ("candidate_payload_sha256", "sha256:" + "4" * 64, "HEADSTONE_PAYLOAD_MISMATCH"),
    ],
)
def test_altered_headstone_refuses(bout: Path, field: str, value: object, code: str) -> None:
    for path in _headstones(bout):
        _edit_json(path, lambda data: data.update({field: value}))
    assert _refusal(bout) == code


def test_headstone_copies_that_differ_refuse(bout: Path) -> None:
    copies = _headstones(bout)
    assert len(copies) == 2
    _edit_json(copies[0], lambda data: data.update(cause_of_death="ORACLE_REJECTED: forged"))
    assert _refusal(bout) == "HEADSTONE_COPIES_DIFFER"


def test_deleted_headstones_refuse(bout: Path) -> None:
    for path in _headstones(bout):
        path.unlink()
    assert _refusal(bout) == "HEADSTONE_FILE_MISSING"


def test_headstone_named_for_survivor_refuses(bout: Path) -> None:
    _manifest(bout, lambda m: m["rounds"][1].update(headstone_file="cemetery/x.headstone.json"))
    assert _refusal(bout) == "HEADSTONE_FOR_SURVIVOR"

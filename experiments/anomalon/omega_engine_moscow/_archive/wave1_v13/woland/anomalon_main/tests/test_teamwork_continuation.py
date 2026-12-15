"""Continue the same work; unavailable/exhausted/stalled never means clean."""

import base64
import hashlib
import json
import sys
import tempfile

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import (
    create_teamwork_run as _create_teamwork_run,
)
from omega_engine_woland.tests.teamwork_support import (
    advance_until,
    fixture_acceptance,
    fixture_host_observation,
    role_observation,
)
from omega_engine_woland.use_cases.teamwork import (
    IntelligenceRead,
    next_action,
    observe,
    resume_teamwork,
)


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def create_teamwork_run(*args, **kwargs):
    if not kwargs.get("intelligence"):
        kwargs.setdefault("acceptance_check", fixture_acceptance())
    kwargs.setdefault("historical_v3", True)
    return _create_teamwork_run(*args, **kwargs)


def submit(run, *, findings=(), blocked=False, artifacts=None, intelligence=None):
    action = next_action(run)
    if action.communication == "host" and not blocked:
        return observe(run, fixture_host_observation(action, findings=findings))
    if action.kind in ("build", "repair") and artifacts is None:
        artifacts = {"pure-fixture-candidate": "f" * 64}
    result = role_observation(action, findings=findings, blocked=blocked,
        artifacts=artifacts, intelligence=intelligence)
    if run.executor == "openrouter" and action.kind == "learn" and not blocked:
        from omega_engine_woland.use_cases.teamwork_pfp import (
            check_teamwork_reply,
            prepare_teamwork_turn,
        )
        result = check_teamwork_reply(action, prepare_teamwork_turn(action),
            base64.b64decode(result.metadata["pfp"]["raw_reply_base64"]), worker="openrouter:pure-fixture")
    return observe(run, result)


def built_run(*, artifacts=None, **kwargs):
    run = advance_until(create_teamwork_run("Original", **kwargs), kind="build")
    return submit(run, artifacts=artifacts)


def review_round(run, *, findings=()):
    first = True
    while (action := next_action(run)) is not None and action.kind == "review":
        run = submit(run, findings=findings if first else ())
        first = False
    return run


def complete(run):
    while next_action(run) is not None:
        run = submit(run)
    return run


def resume(run, **kwargs):
    if not run.continuation_status["coverage_gaps"]:
        while (action := next_action(run)) is not None and action.kind in ("ddc_store", "learn", "digest", "ddc_complete"):
            run = submit(run)
    return resume_teamwork(run, parent_state_path="retained-parent.json",
        parent_state_sha256="a" * 64, reason="Required external tool is now available", **kwargs)


def test_resume_blocked_action_retains_task_mode_failure_and_same_allowance():
    run = built_run(run_id="same", artifacts={"result": "actual-bytes"})
    run = submit(run, blocked=True)
    run = complete(run)
    failed = run.observations
    continued = resume(run)
    assert continued.run_id == run.run_id
    assert continued.executor == run.executor
    assert continued.objective == run.objective
    assert continued.observations == failed
    assert next_action(continued).kind == "review"
    assert next_action(continued).artifacts == {"result": "actual-bytes"}
    assert continued.continuation_status["remaining_repairs"] == 1
    assert continued.continuation_status["actions_used"] == 11
    assert complete(continued).work_status == "completed"


def test_exhaustion_needs_explicit_additive_grant_and_keeps_spent_history():
    run = built_run(max_repairs=1, artifacts={"file": "before"})
    run = review_round(run, findings=("fix",))
    run = submit(run, artifacts={"file": "changed"})
    run = review_round(run, findings=("still open",))
    run = complete(run)
    assert run.work_status == "partial"
    assert run.continuation_status["reason"] == "REPAIR_ALLOWANCE_EXHAUSTED"
    with pytest.raises(ValueError, match="ALLOWANCE_REQUIRED"):
        resume(run)
    continued = resume(run, additional_repairs=1, additional_actions=32)
    assert continued.observations == run.observations
    assert continued.max_repairs == run.max_repairs == 1
    assert continued.continuation_status["repairs_used"] == 1
    assert continued.continuation_status["repair_allowance"] == 2
    assert next_action(continued).kind == "repair"
    continued = submit(continued, artifacts={"file": "really fixed"})
    assert complete(continued).work_status == "completed"


def test_unchanged_findings_and_artifacts_stop_no_progress():
    run = built_run(max_repairs=3, artifacts={"file": "same"})
    run = review_round(run, findings=("repair this",))
    run = submit(run, artifacts={"file": "same"})
    run = review_round(run, findings=("repair this", "repair this"))
    run = complete(run)
    assert run.work_status == "partial"
    assert run.continuation_status["reason"] == "NO_PROGRESS"
    assert run.continuation_status["open_findings"] == ["repair this"]
    assert run.continuation_status["remaining_repairs"] == 2
    continued = resume(run)
    assert next_action(continued).kind == "repair"
    assert continued.continuation_status["repairs_used"] == 1


def test_total_actions_include_unavailable_attempts_and_grants_do_not_reset():
    run = submit(create_teamwork_run("Original", max_actions=6))
    run = submit(run, blocked=True)
    run = complete(run)
    with pytest.raises(ValueError, match="ALLOWANCE_REQUIRED"):
        resume(run)
    continued = resume(run, additional_actions=4)
    assert continued.max_actions == 6
    assert continued.continuation_status["actions_used"] == 6
    assert continued.continuation_status["action_allowance"] == 10
    assert next_action(continued).kind == "review"


def test_blocked_repair_attempt_still_consumes_allowance():
    run = built_run(max_repairs=1)
    run = review_round(run, findings=("fix",))
    run = submit(run, blocked=True)
    run = complete(run)
    assert run.continuation_status["repairs_used"] == 1
    with pytest.raises(ValueError, match="ALLOWANCE_REQUIRED"):
        resume(run)
    continued = resume(run, additional_repairs=1)
    assert next_action(continued).kind == "repair"
    assert next_action(continued).findings == ("fix",)


def test_unavailable_first_build_retains_original_intelligence_frontier():
    run = create_teamwork_run("Original", intelligence=IntelligenceRead(initial_task_id="root",
        source_id="source", source_locator="source.json", findings=("retained original obstruction",)),
        checker_id="check", check_command=("check",))
    run = advance_until(run, kind="build")
    run = submit(run, blocked=True)
    continued = resume(run)
    assert continued.continuation_status["open_findings"] == ["retained original obstruction"]
    assert next_action(continued).findings == ("retained original obstruction",)


def test_intake_coverage_cannot_be_cleared_by_resuming():
    run = create_teamwork_run("Original", intelligence=IntelligenceRead(
        initial_task_id="root", source_id="unreadable", source_locator="source",
        coverage_gaps=("missing bytes",)), checker_id="check", check_command=("check",))
    assert run.work_status == "blocked"
    with pytest.raises(ValueError, match="INTAKE_COVERAGE_OPEN"):
        resume(run, additional_actions=3)


def test_blocked_action_retains_findings_it_did_manage_to_observe():
    run = submit(create_teamwork_run("Original"))
    run = submit(run, blocked=True, findings=("observed before tool failure",))
    assert next_action(resume(run)).findings == ("observed before tool failure",)


def test_unreadable_descendant_cannot_disappear_on_resume():
    run = create_teamwork_run("Original")
    run = submit(run)
    source = IntelligenceRead(initial_task_id="root", source_id="child", source_locator="bad.json",
                              coverage_gaps=("unparsed obligation",))
    run = submit(run, blocked=True, intelligence=source)
    assert run.continuation_status["coverage_gaps"] == ["unparsed obligation"]
    with pytest.raises(ValueError, match="SOURCE_COVERAGE_OPEN"):
        resume(run, additional_actions=3)


def test_resume_keeps_remote_mode_and_cli_never_recreates_gateway(tmp_path, capsys):
    from omega_engine_woland.entrypoints.teamwork_cli import main
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_episode_admission
    run = submit(create_teamwork_run("Original", executor="openrouter"), blocked=True)
    run = complete(run)
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    assert resume(run).executor == "openrouter"
    path = tmp_path / "remote.json"
    path.write_text(run.model_dump_json())
    assert main(["resume", "--state", str(path), "--output", str(tmp_path / "child.json"),
        "--reason", "Try again"]) == 2
    assert "OPENROUTER_RESUME_UNBOUND" in capsys.readouterr().out
    assert not (tmp_path / "child.json").exists()


def test_resumed_persistence_uses_new_snapshot_key_without_changing_run_id(tmp_path, monkeypatch, capsys):
    from omega_engine_operating_system.adapters.intelligence_custody import intelligence_root
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.entrypoints.teamwork_cli import _persist
    from omega_engine_woland.use_cases import skill_run_persistence
    monkeypatch.setattr(intelligence_root, "resolve_intelligence_repo_root", lambda: tmp_path)
    recorded = []
    def writer(destination, **request):
        recorded.append(request)
        return Ok(destination / "runs" / request["task_key"])
    monkeypatch.setattr(skill_run_persistence, "persist_skill_run", writer)
    run = submit(create_teamwork_run("Original", run_id="logical-root"), blocked=True)
    run = complete(run)
    assert _persist(run) == 0
    continued = resume(run)
    assert _persist(continued) == 0
    assert recorded[0]["task_key"] == "logical-root"
    assert recorded[1]["task_key"] != "logical-root"
    assert recorded[1]["summary"]["teamwork"]["run_id"] == "logical-root"


def test_completed_and_pending_runs_cannot_be_restarted():
    pending = create_teamwork_run("Original")
    with pytest.raises(ValueError, match="RUN_NOT_STOPPED"):
        resume(pending)
    completed = complete(pending)
    with pytest.raises(ValueError, match="RUN_NOT_STOPPED"):
        resume(completed)


def test_cli_continuation_preserves_parent_bytes_and_rejects_stale_parent(tmp_path, capsys):
    from omega_engine_woland.entrypoints.teamwork_cli import main
    state, result_file, child = tmp_path / "original.json", tmp_path / "result.json", tmp_path / "continued.json"
    assert main(["start", "--state", str(state), "--objective", "Original",
        "--checker-id", "fixture-selected-original", "--historical-v3", "--check-command", sys.executable,
        "-c", "raise SystemExit(0)"]) == 0
    assert main(["check", "--state", str(state)]) == 0
    capsys.readouterr()
    result_file.write_bytes(b"Malformed current-IDE reply")
    # W-01: the same seat is asked again up to four attempts; the fourth refusal stops the run.
    for _attempt in range(3):
        assert main(["submit", "--state", str(state), "--raw-reply", str(result_file)]) == 0
        assert json.loads(capsys.readouterr().out)["work_status"] != "blocked"
    assert main(["submit", "--state", str(state), "--raw-reply", str(result_file)]) == 2
    capsys.readouterr()
    assert main(["ddc-store", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 2
    report = json.loads(capsys.readouterr().out)
    assert report.get("next_action", {}).get("kind") == "learn", report
    from omega_engine_woland.use_cases.teamwork import TeamworkRun
    stopped = TeamworkRun.model_validate_json(state.read_bytes())
    action = next_action(stopped)
    learned = role_observation(action)
    result_file.write_bytes(base64.b64decode(learned.metadata["pfp"]["raw_reply_base64"]))
    assert main(["submit", "--state", str(state), "--raw-reply", str(result_file)]) == 2
    capsys.readouterr()
    assert main(["digest", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 2
    capsys.readouterr()
    assert main(["ddc-complete", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 2
    capsys.readouterr()
    parent = state.read_bytes()
    assert main(["resume", "--state", str(state), "--output", str(child),
        "--reason", "Retry with the actual bound reply"]) == 0
    assert state.read_bytes() == parent
    continued = TeamworkRun.model_validate_json(child.read_text())
    assert continued.continuations[0].parent_state_sha256 == hashlib.sha256(parent).hexdigest()
    state.write_bytes(parent + b" ")
    before = child.read_bytes()
    assert main(["submit", "--state", str(child), "--raw-reply", str(result_file)]) == 2
    assert child.read_bytes() == before
    assert "CONTINUATION_PARENT_CHANGED" in capsys.readouterr().out

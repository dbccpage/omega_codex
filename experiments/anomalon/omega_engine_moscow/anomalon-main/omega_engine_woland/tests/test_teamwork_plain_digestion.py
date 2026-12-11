"""Current feedback, with explicit model fixtures and actual host controls."""

import hashlib
import os
import sys

import pytest

from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_acceptance,
    bind_episode_admission,
    execute_host_action,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import bind_native_gate_check
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import fixture_acceptance, role_observation
from omega_engine_woland.use_cases.teamwork import TeamworkRun, next_action, observe


def native_check(tmp_path, *, policy="diagnostic"):
    return bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        policy=policy, receipt_directory=tmp_path / "native-gates")


@pytest.mark.parametrize("regress_learning,original_wrong,historical_v3", [
    (False, False, False), (True, True, True), (True, False, False)],
    ids=["current-clean", "compatibility-v3-two-repairs", "current-learning-repair"])
def test_ordinary_run_digests_actual_native_intelligence_and_learning(
        tmp_path, capsys, regress_learning, original_wrong, historical_v3):
    """Model proposals are fixtures; checker, native storage and semantic reads are real."""
    artifact = tmp_path / "answer.txt"
    artifact.write_text("wrong" if original_wrong else "correct")
    command = (sys.executable, "-c",
        f"from pathlib import Path; raise SystemExit(Path({str(artifact)!r}).read_text() != 'correct')")
    run = create_teamwork_run("Keep answer correct", max_actions=85, max_repairs=2,
        acceptance_check=bind_acceptance("actual.file.v1", command), historical_v3=historical_v3,
        native_gate_check=None if historical_v3 else native_check(tmp_path))
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    initial_binding = run.episode_binding
    stored = []
    while (action := next_action(run)) is not None:
        if action.communication == "host":
            if action.kind == "digest" and not regress_learning:
                from omega_engine_woland.entrypoints.teamwork_cli import main

                state = tmp_path / "task.json"
                state.write_text(run.model_dump_json())
                assert main(["digest", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 0
                capsys.readouterr()
                result = TeamworkRun.model_validate_json(state.read_bytes()).observations[-1]
            else:
                result = execute_host_action(run, action, output_dir=tmp_path / "native")
            if action.kind == "ddc_store":
                assert result.intelligence is not None, "Native storage alone must not bypass semantic intake"
                assert result.intelligence.source_locator == result.ddc_program.run_path
                if not regress_learning:
                    assert not result.intelligence.findings, "Future reuse is not a current task defect"
                stored.append(result.intelligence)
            if action.kind == "digest":
                assert result.intelligence and not result.intelligence.coverage_gaps
                assert result.intelligence.parent_source_id == action.intelligence.source_id
                stored.append(result.intelligence)
            run = observe(run, result)
        else:
            metadata = None
            if action.kind == "repair":
                artifact.write_text("correct")
            elif action.kind == "learn" and regress_learning:
                artifact.write_text("learning regression")
                metadata = {"changed_paths": [str(artifact)], "verification": ["Actual file changed"]}
            run = observe(run, role_observation(action, content=artifact.read_text(),
                artifacts=hashes(artifact) if action.kind in ("build", "repair") or metadata else None,
                metadata=metadata))
    assert run.work_status == "completed" and run.retinue_coverage["complete"]
    assert len(stored) >= 2 and not stored[-1].findings
    assert run.intelligence is None and run.episode_binding == initial_binding
    assert run.observations[-1].ddc_program.premises["source_reads"][-1]["source_id"] == stored[-1].source_id
    assert [item.check.exit_status for item in run.observations
        if item.metadata.get("role_id") == "host_acceptance"] == (
            [1, 0, 1, 0] if original_wrong else [0, 1, 0] if regress_learning else [0, 0])
    if not regress_learning:
        assert [item.metadata["native_gate_receipt"]["scope"]["stage"] for item in run.observations
            if "native_gate_receipt" in item.metadata] == [
                "native_intake", "native_pre", "native_post", "native_learn_pre", "native_learn_post"]
        assert run.native_gate_coverage["coverage_complete"]
        assert not run.native_gate_coverage["all_pass"]
        assert run.observations[-2].metadata["learning_stage"] == "review"
        assert run.observations[-3].intelligence is not None
        assert "native_gate_receipt" in run.observations[-4].metadata
        from omega_engine_woland.infrastructure.teamwork_cleanup_host import _readback

        assert _readback(run) == hashes(artifact)
    elif not historical_v3:
        receipts = [item.metadata["native_gate_receipt"] for item in run.observations
            if "native_gate_receipt" in item.metadata]
        assert len(receipts) == 6 and all(item["summary"]["coverage_complete"] for item in receipts)
        assert receipts[-1]["scope"]["stage"] == "native_post"


def hashes(path):
    return {str(path): hashlib.sha256(path.read_bytes()).hexdigest()}


@pytest.mark.parametrize("strict_native", [False, True])
def test_stopped_ordinary_run_digests_actual_stop_without_new_acceptance(tmp_path, strict_native):
    run = create_teamwork_run("Bounded stopped work", max_actions=48 if strict_native else 5,
        native_gate_check=native_check(tmp_path, policy="require_pass" if strict_native else "diagnostic"),
        acceptance_check=bind_acceptance("never-executed.v1", (sys.executable, "-c", "raise SystemExit(9)")))
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    original_binding = run.episode_binding
    kinds = []
    while (action := next_action(run)) is not None:
        kinds.append(action.kind)
        result = (execute_host_action(run, action, output_dir=tmp_path / "native")
            if action.communication == "host" else role_observation(action))
        run = observe(run, result)
    assert kinds == (["review", "native_gates"] if strict_native else []) + [
        "ddc_store", "learn", "digest", "native_gates", "ddc_complete"]
    assert run.work_status == ("blocked" if strict_native else "partial")
    assert run.continuation_status["reason"] == ("NATIVE_GATE_POLICY_STOP" if strict_native else "ACTION_ALLOWANCE_EXHAUSTED")
    assert run.continuation_status["evaluations_used"] == 0
    assert len(run.observations) == (7 if strict_native else 5)
    assert strict_native or run.max_actions == 5
    assert run.episode_binding == original_binding
    descendant = run.observations[-3].intelligence
    assert descendant and descendant.findings and not descendant.coverage_gaps
    assert descendant.parent_source_id == run.observations[2 if strict_native else 0].intelligence.source_id
    assert run.observations[-1].ddc_program.premises["source_reads"][-1]["source_id"] == descendant.source_id


def test_new_feedback_requires_room_for_its_entire_stopped_finish():
    with pytest.raises(ValueError, match="FINISH_ALLOWANCE_REQUIRED"):
        create_teamwork_run("No budget invention", max_actions=3, acceptance_check=fixture_acceptance())


def test_current_no_learning_cannot_remove_the_required_retinue_finish():
    with pytest.raises(ValueError, match="RETINUE_LEARNING_REQUIRED"):
        create_teamwork_run("Required learning", learn_after_run=False,
            acceptance_check=fixture_acceptance())


def test_remote_ordinary_task_keeps_its_source_bound_host_acceptance():
    run = create_teamwork_run("Remote proposals with real host acceptance", executor="openrouter",
        acceptance_check=fixture_acceptance())
    assert run.executor == "openrouter" and run.acceptance_check == fixture_acceptance()
    assert next_action(run).role_id == "hella" and next_action(run).communication == "deterministic"

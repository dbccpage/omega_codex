"""Offline model counterexamples with actual native/checker/digestion readback."""

import copy
import json
import sys

import pytest

from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_acceptance,
    bind_episode_admission,
    execute_host_action,
)
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import role_observation
from omega_engine_woland.tests.test_teamwork_plain_digestion import hashes, native_check
from omega_engine_woland.use_cases.teamwork import TeamworkObservation, next_action, observe
from omega_engine_woland.use_cases.teamwork_pfp import check_teamwork_reply, prepare_teamwork_turn


def learning_reply(action, *, false_claim=False):
    turn = prepare_teamwork_turn(action)
    answer = dict(summary="Automatic dispatch is halted due to unknown provider costs" if false_claim
        else "Captured provider costs are known; no stop was observed. Future calls still need admission.",
        findings=[], lessons=["Separate captured known costs from hypothetical unknown-cost policy."],
        no_change_reason="The original artifact is correct; correct the unsupported learning claim only.",
        **action.ddc_program.learning_reply_binding)
    return check_teamwork_reply(action, turn, json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": answer}).encode(),
        worker="openrouter:offline-fixture")


@pytest.mark.parametrize("scenario", ["benign", "false_learning", "unknown_review"])
def test_actual_run_reviews_learning_before_closure(tmp_path, scenario):
    artifact = tmp_path / "answer.txt"
    artifact.write_text("correct")
    original = artifact.read_bytes()
    command = (sys.executable, "-c", f"from pathlib import Path; raise SystemExit(Path({str(artifact)!r}).read_text() != 'correct')")
    run = create_teamwork_run("Keep the answer correct", executor="openrouter", max_actions=80,
        max_repairs=2, native_gate_check=native_check(tmp_path),
        acceptance_check=bind_acceptance("actual.file.v1", command))
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    binding = run.episode_binding
    learning, reviews, provider_proposals = [], [], 0
    while (action := next_action(run)) is not None:
        if action.communication == "host":
            result = execute_host_action(run, action, output_dir=tmp_path / "native")
        elif action.kind == "learn":
            result = learning_reply(action, false_claim=scenario == "false_learning" and not learning)
            learning.append(result)
        elif action.phase == "learning_review":
            assert action.kind == "review" and action.role_id == "koroviev"
            context = action.learning_context
            from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
                validate_learning_context,
            )
            validate_learning_context(action)
            altered = copy.deepcopy(context)
            altered["digestion"]["metadata"]["digestion_review"]["errors"] = ["Unobserved injected error"]
            with pytest.raises(ValueError, match="LEARNING_DIGEST_BINDING_MISMATCH"):
                validate_learning_context(action.model_copy(update={"learning_context": altered}))
            assert context["learning"]["action_id"] == learning[-1].action_id
            assert context["host_observation"]["billing_status"] == "KNOWN_COST"
            assert context["digestion"]["intelligence"]["source_id"] in [s.source_id for s in action.source_reads]
            reviews.append(action)
            if scenario == "unknown_review":
                result = TeamworkObservation(action_id=action.action_id, worker="offline provider refusal",
                    summary="The submitted review has unknown cost", blocked=True,
                    metadata={"role_id": action.role_id, "failure_code": "UNKNOWN_COST",
                        "attempt_id": action.action_id, "cost_usd": None})
            else:
                findings = ("The learned halt contradicts the captured known-cost, unstopped run",) if (
                    scenario == "false_learning" and len(learning) == 1) else ()
                result = role_observation(action, findings=findings)
        else:
            result = role_observation(action, content="correct",
                artifacts=hashes(artifact) if action.kind == "build" else None)
        if action.communication == "pfp" and not result.blocked:
            provider_proposals += 1
            result = result.model_copy(update={"metadata": {**result.metadata,
                "attempt_id": action.action_id, "cost_usd": 0.0001,
                "attempt_state": "CompletedSettled"}})
        run = observe(run, result)
        assert len(run.observations) <= run.max_actions
    assert reviews, "Digestion must be followed by an actual PFP review of learned output"
    assert run.episode_binding == binding and artifact.read_bytes() == original
    assert run.retinue_coverage["complete"]
    if scenario == "unknown_review":
        assert run.work_status == "blocked"
        assert run.continuation_status["reason"] == "UNKNOWN_COST"
        assert run.continuation_status["semantic_review_pending"]
        assert len(reviews) == len(learning) == 1
        failed_index = next(i for i, item in enumerate(run.observations) if item.blocked)
        assert all(item.metadata.get("execution_kind") == "host" for item in run.observations[failed_index + 1:])
    else:
        assert run.work_status == "completed" and not run.continuation_status["semantic_review_pending"]
        assert len(learning) == (2 if scenario == "false_learning" else 1)
        assert len(reviews) == (3 if scenario == "false_learning" else 1)
        assert [item.check.exit_status for item in run.observations
            if item.metadata.get("role_id") == "host_acceptance"] == ([0, 0, 0] if len(learning) == 2 else [0, 0])
        assert len([item for item in run.observations if "native_gate_receipt" in item.metadata]) == 5
        from omega_engine_woland.infrastructure.teamwork_cleanup_host import _readback
        assert _readback(run) == hashes(artifact)
        if scenario == "false_learning":
            assert any(item.metadata.get("pfp") == learning[0].metadata["pfp"] for item in run.observations)
            assert "unknown provider costs" in learning[0].summary
            assert not any(item.metadata.get("role_id") == "margarita" and item.content
                for item in run.observations)


def test_correction_does_not_replace_consumed_program_without_finish_allowance():
    """Pure contract fixture, not evidence of native storage or model execution."""
    from omega_engine_woland.tests.teamwork_support import (
        fixture_acceptance,
        fixture_host_observation,
    )

    run = create_teamwork_run("Retain the original consumed program", historical_v3=True,
        max_actions=30, acceptance_check=fixture_acceptance())
    stores = []
    while (action := next_action(run)) is not None:
        if action.communication == "host":
            result = fixture_host_observation(action)
            if action.kind == "ddc_store":
                stores.append(result.ddc_program)
        else:
            result = role_observation(action, artifacts={"fixture": "a" * 64} if action.kind == "build" else None,
                findings=("Correct the unsupported lesson",) if action.phase == "learning_review" else ())
        run = observe(run, result)
    assert run.work_status == "partial" and len(run.observations) <= 30
    assert run.continuation_status["reason"] == "ACTION_ALLOWANCE_EXHAUSTED"
    assert run.continuation_status["semantic_review_pending"]
    assert len(stores) == 1, "A new program needs both a consuming learner and its stopped finish"
    assert run.continuation_status["open_findings"] == ["Correct the unsupported lesson"]

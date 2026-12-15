"""The shared writer retains pending requests before any worker reply exists."""
from types import SimpleNamespace

from omega_engine_woland.infrastructure import teamwork_state as state
from omega_engine_woland.use_cases.teamwork import TeamworkBrief, TeamworkRun, next_action


def test_pending_projection_does_not_change_action_identity():
    run = TeamworkRun(run_id="binding", objective="preserved seed", brief=TeamworkBrief(density_dimension=128))
    action = next_action(run)
    saved = run.model_copy(update={"pending_prompt": {"action_id": action.action_id, "status": "PREPARED"}})
    assert next_action(saved) == action
    assert next_action(TeamworkRun.model_validate_json(saved.model_dump_json())) == action


def test_pending_request_and_reporting_failure_preserve_saved_state(tmp_path, monkeypatch):
    run = TeamworkRun(run_id="pending", objective="seed", brief=TeamworkBrief(density_dimension=128))
    action = SimpleNamespace(action_id="a1", communication="pfp")
    monkeypatch.setattr(state, "next_action", lambda _: action)
    from omega_engine_woland.use_cases import teamwork_pfp
    turn = SimpleNamespace(prompt=SimpleNamespace(to_dict=lambda: {"system": "instructions", "user": "rendered seed"}),
                           binding={"input_sha256": "pinned"}, observation_metadata={"density": {"user": {"status": "OBSERVED"}}})
    monkeypatch.setattr(teamwork_pfp, "prepare_teamwork_turn", lambda _: turn)
    path = tmp_path / "state.json"

    def failed_reporting(path, captured, **options):
        assert TeamworkRun.model_validate_json(path.read_bytes()) == captured
        assert not options["finalize"]
        return {"status": "REPORTING_FAILED", "task_outcome_changed": False}

    monkeypatch.setattr(state, "checkpoint_reports", failed_reporting)
    assert state.save_teamwork_state(path, run, new=True)["status"] == "REPORTING_FAILED"
    saved = TeamworkRun.model_validate_json(path.read_bytes())
    assert saved.pending_prompt["user"] == "rendered seed"
    assert saved.pending_prompt["binding"] == turn.binding
    assert not saved.observations
    assert run.pending_prompt is None


def test_preparation_failure_still_leaves_recoverable_checkpoint(tmp_path, monkeypatch):
    run = TeamworkRun(run_id="failed", objective="seed", brief=TeamworkBrief(density_dimension=128))
    monkeypatch.setattr(state, "next_action", lambda _: SimpleNamespace(action_id="a1", communication="pfp"))
    from omega_engine_woland.use_cases import teamwork_pfp

    def refuse(_):
        raise ValueError("FORGE_PREPARATION_CHANGED")

    monkeypatch.setattr(teamwork_pfp, "prepare_teamwork_turn", refuse)
    monkeypatch.setattr(state, "checkpoint_reports", lambda *a, **k: {"status": "MATERIALIZED"})
    path = tmp_path / "state.json"
    state.save_teamwork_state(path, run)
    saved = TeamworkRun.model_validate_json(path.read_bytes())
    assert saved.pending_prompt == {"action_id": "a1", "status": "PREPARATION_FAILED", "error": "FORGE_PREPARATION_CHANGED"}


def test_legacy_state_has_no_new_wire_fields_or_reporting(tmp_path, monkeypatch):
    run = TeamworkRun(run_id="historical", objective="seed")
    monkeypatch.setattr(state, "next_action", lambda _: None)
    monkeypatch.setattr(state, "checkpoint_reports", lambda *a, **k: (_ for _ in ()).throw(AssertionError("legacy reporting")))
    path = tmp_path / "state.json"
    state.save_teamwork_state(path, run)
    assert path.read_text(encoding="utf-8") == run.model_dump_json(indent=2) + "\n"
    assert "pending_prompt" not in run.model_dump()

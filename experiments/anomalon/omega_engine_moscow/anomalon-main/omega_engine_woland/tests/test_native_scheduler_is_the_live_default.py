"""The live Woland stage scheduler is the native host's; Python builds no second one."""

from __future__ import annotations

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland import runtime as woland_runtime
from omega_engine_woland.runtime import NativeSchedulerUnavailable
from omega_engine_woland.domain.packets import WorkPacketV1


class _Record:
    def __init__(self, profile_name: str) -> None:
        self.profile_name = profile_name
        self.assignments = ()

    def to_dict(self) -> dict[str, str]:
        return {"profile_name": self.profile_name}


def _assembly(profile_name: str) -> tuple[_Record, _Record, _Record, _Record, _Record]:
    record = _Record(profile_name)
    return (record, record, record, record, record)


def _packet() -> WorkPacketV1:
    return WorkPacketV1(
        task_key="connection-probe",
        scene_id="act1_perception",
        objective="Connection probe.",
        input_artifact_refs=(),
        acceptance_criteria=("Start at the entry scene.",),
        budget_units=1,
        evaluator_epoch_id="sha256:" + ("ab" * 32),
    )


def _state_payload() -> dict[str, object]:
    return {
        "run_key": "connection-probe",
        "profile_id": "sha256:" + ("cd" * 32),
        "current_scene_id": "act1_perception",
        "visit_counts": [{"scene_id": "act1_perception", "count": 1}],
        "result_ids": [],
        "progress_measure_ids": [],
        "remaining_budget": 1,
        "scene_steps": 0,
        "dry_rounds": 0,
        "terminal_status": "RUNNING",
        "authority_effect": "None",
        "schema_version": "omega.oeas.swarm-run-state.v1",
    }


def _core_loader(*args: object, **kwargs: object) -> tuple[_Record, ...]:
    return _assembly("woland_council_core_cast")


def test_default_scheduler_is_the_native_host(monkeypatch) -> None:
    calls: list[tuple[tuple[object, ...], dict[str, object]]] = []

    def loader(*args: object, **kwargs: object) -> tuple[_Record, ...]:
        calls.append((args, kwargs))
        return _assembly("woland_council_core_cast")

    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", loader)
    scheduler = woland_runtime.native_stage_scheduler()
    assert calls == [((), {"retinue_mode": "core"})]
    assert type(scheduler).__name__ == "NativeHostScheduler"
    assert scheduler.retinue_mode == "core"
    assert not hasattr(woland_runtime, "DeterministicSchedulerV1")


def test_explicit_full_retinue_is_passed_to_the_loader(monkeypatch) -> None:
    seen: dict[str, object] = {}

    def loader(*args: object, **kwargs: object) -> tuple[_Record, ...]:
        seen.update(kwargs)
        return _assembly("woland_council_larger_cast")

    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", loader)
    scheduler = woland_runtime.native_stage_scheduler(retinue_mode="full")
    assert seen == {"retinue_mode": "full"}
    assert scheduler.retinue_mode == "full"


def test_a_profile_for_the_other_retinue_is_refused(monkeypatch) -> None:
    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", _core_loader)
    with pytest.raises(NativeSchedulerUnavailable, match="for retinue mode full"):
        woland_runtime.native_stage_scheduler(retinue_mode="full")


def test_unknown_retinue_mode_is_refused_before_the_loader(monkeypatch) -> None:
    def loader(*args: object, **kwargs: object) -> tuple[_Record, ...]:
        raise AssertionError("loader must not run")

    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", loader)
    with pytest.raises(ValueError, match="core or full"):
        woland_runtime.native_stage_scheduler(retinue_mode="medium")


def test_missing_native_host_is_a_typed_refusal(monkeypatch) -> None:
    def loader(*args: object, **kwargs: object) -> tuple[_Record, ...]:
        failure = ValueError("the native binary is not built")
        failure.refusal_code = "HOST_BINARY_NOT_FOUND"
        raise failure

    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", loader)
    with pytest.raises(NativeSchedulerUnavailable, match="HOST_BINARY_NOT_FOUND"):
        woland_runtime.native_stage_scheduler()


def test_start_calls_the_native_scheduler(monkeypatch) -> None:
    seen: dict[str, object] = {}

    def invoke(operation: str, **payload: object) -> Ok:
        seen["operation"] = operation
        seen["run_key"] = payload.get("run_key")
        assert "definition" in payload and "packet" in payload
        return Ok(_state_payload())

    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", _core_loader)
    monkeypatch.setattr(woland_runtime, "_native_invoke", invoke)
    state = woland_runtime.native_stage_scheduler().start("connection-probe", _packet())
    assert seen["operation"] == "scheduler_start"
    assert seen["run_key"] == "connection-probe"
    assert state.current_scene_id == "act1_perception"
    assert state.authority_effect == "None"


def test_unknown_native_scheduler_operation_is_unavailable(monkeypatch) -> None:
    def invoke(operation: str, **payload: object) -> Err:
        return Err(
            Refusal(
                "WOLAND_NATIVE_INPUT_INVALID",
                "unknown Woland support operation",
                "omega_engine_woland.domain.native",
            )
        )

    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", _core_loader)
    monkeypatch.setattr(woland_runtime, "_native_invoke", invoke)
    with pytest.raises(NativeSchedulerUnavailable, match="unknown Woland support operation"):
        woland_runtime.native_stage_scheduler().start("connection-probe", _packet())


def test_semantic_scheduler_refusal_stays_a_value_error(monkeypatch) -> None:
    def invoke(operation: str, **payload: object) -> Err:
        return Err(
            Refusal(
                "OEAS_SCHEDULER_START_REFUSED",
                "initial work packet must target the graph entry scene",
                "oeas-scheduler",
            )
        )

    monkeypatch.setattr(woland_runtime, "load_woland_council_profile", _core_loader)
    monkeypatch.setattr(woland_runtime, "_native_invoke", invoke)
    with pytest.raises(ValueError, match="entry scene"):
        woland_runtime.native_stage_scheduler().start("connection-probe", _packet())

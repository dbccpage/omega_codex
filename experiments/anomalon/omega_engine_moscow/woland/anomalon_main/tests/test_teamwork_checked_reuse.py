"""Checked DDC bytes are applied by the host after a bound builder acknowledgement."""

import json
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.checked_reuse import BoundReuseFile
from omega_engine_woland.infrastructure.teamwork_file_host import file_text_executor
from omega_engine_woland.tests.test_checked_ddc_reuse import TARGET, invoke
from omega_engine_woland.tests.test_checked_ddc_reuse import registered as registered
from omega_engine_woland.tests.test_teamwork_openrouter import (
    Gateway,
    OfflineFixtureOpenRouterTeamworkExecutor,
    action,
)
from omega_engine_woland.use_cases.teamwork import TeamworkBrief
from omega_engine_woland.use_cases.teamwork_pfp import validate_teamwork_observation


def pending(fixture, result):
    return action().model_copy(update={"objective": TARGET, "brief": TeamworkBrief(
        response_profile="compact-v1", task_premises=fixture["target_premises"],
        checked_reuse_registry=BoundReuseFile(path=str(fixture["registry_path"]),
            sha256=fixture["expected_registry_sha256"]), checked_reuse_result=result,
        checked_reuse_candidate=Path(result.output_path).read_text(encoding="utf-8"))})


def test_registered_candidate_is_not_misreported_as_model_generated(registered, tmp_path):
    checked = invoke(registered)
    assert isinstance(checked, Ok)
    item = pending(registered, checked.value)
    acknowledgement = {"recipe_id": checked.value.recipe_id,
                       "candidate_sha256": checked.value.target_candidate_sha256}
    gateway = Gateway(json.dumps(acknowledgement))
    output = tmp_path / "workflow_candidate.json"
    observed = file_text_executor(OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model"), output)(item)
    assert not observed.blocked
    assert output.read_bytes() == Path(checked.value.output_path).read_bytes()
    assert observed.metadata["artifact_encoding"] == "checked-ddc-reuse-acknowledgement-v1"
    assert "acknowledged checked DDC" in observed.metadata["host_summary"]
    validate_teamwork_observation(item, observed)
    assert len(registered["callbacks"]) == 2  # Dispatch cannot borrow or invent a fresh check.


def test_changed_registered_source_stops_before_a_provider_call(registered, tmp_path):
    checked = invoke(registered).value
    item = pending(registered, checked)
    gateway = Gateway("should not be sent")
    registered["source_candidate"].write_text("changed")
    with pytest.raises(ValueError):
        file_text_executor(OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model"),
                           tmp_path / "never.json")(item)
    assert gateway.calls == []


def test_wrong_current_premises_cannot_consume_a_matching_seed(registered, tmp_path):
    checked = invoke(registered).value
    item = pending(registered, checked)
    item = item.model_copy(update={"brief": item.brief.model_copy(update={"task_premises": {"fake": True}})})
    gateway = Gateway("should not be sent")
    with pytest.raises(ValueError, match="CHECKED_REUSE_CURRENT_TASK_MISMATCH"):
        file_text_executor(OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model"),
                           tmp_path / "never.json")(item)
    assert gateway.calls == []

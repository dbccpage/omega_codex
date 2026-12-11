"""Every parsed researcher reply goes through the real response validator.

Review finding (2026-11-17, anomalon 412505bf): ``_record`` validated a reply only
when the parsed value was not ``None``, so the JSON reply ``null`` was accepted at
stages 1, 2, 3 and 8 with no validator call, and raised ``AttributeError`` at the
critic stages 6 and 7 before any record was written.

These tests use the native ``research_response_validate`` operation on the fixture
pack. The controller and run custody are in-memory recorders so the test can read
the exact record command that would be charged.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import types
from pathlib import Path
from typing import Any

import pytest
import yaml

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.infrastructure.researcher.native_research_host import (
    NativeResearchLoopHost,
)
from omega_engine_woland.use_cases.researcher.researcher_swarm import (
    ResearchLoopUseCase,
    _parse_and_validate,
)

PACK = Path(__file__).resolve().parents[1] / "fixtures" / "research_pack_v1"
FROZEN = "sha256:" + "0" * 64

# Successfully parsed values that are not a stage response.
NON_OBJECTS: tuple[bytes, ...] = (
    b"null",
    b"true",
    b"false",
    b"0",
    b"-1",
    b"3.5",
    b'""',
    b'"a reply"',
    b"[]",
    b'[{"sections": []}]',
)
INCOMPLETE_OBJECTS: tuple[bytes, ...] = (
    b"{}",
    b'{"sections": null}',
    b'{"sections": "objections"}',
    b'{"sections": [{"name": "objections", "rows": "OBJ_STALE"}]}',
)
UNPARSABLE: tuple[bytes, ...] = (
    b"\xff\xfe\x00",  # malformed UTF-8
    b'{"a": NaN}',
    b"{",
    b"",
)


@pytest.fixture(scope="module")
def host() -> NativeResearchLoopHost:
    return NativeResearchLoopHost(PACK)


def _valid_stage_6() -> bytes:
    data = yaml.safe_load((PACK / "examples" / "response_stage_6.yaml").read_text("utf-8"))
    return json.dumps(data).encode("utf-8")


def _loop(host: NativeResearchLoopHost) -> tuple[ResearchLoopUseCase, list[dict[str, Any]]]:
    records: list[dict[str, Any]] = []
    loop = object.__new__(ResearchLoopUseCase)
    loop._host = host
    loop._custody = types.SimpleNamespace(append=lambda *args: Ok(None))
    loop.status = lambda run: Ok(  # type: ignore[method-assign]
        types.SimpleNamespace(checkpoint={"state": {"frozen_sha256": FROZEN}})
    )
    loop._apply = lambda run, command: records.append(command) or Ok("checkpoint")  # type: ignore[method-assign]
    return loop, records


@pytest.mark.parametrize("stage", range(1, 9))
@pytest.mark.parametrize("raw", NON_OBJECTS + INCOMPLETE_OBJECTS)
def test_parsed_non_response_is_refused_by_the_validator(host, stage, raw):
    response, violations = _parse_and_validate(host, stage, raw, None)
    assert response == json.loads(raw)
    assert violations, f"stage {stage} accepted {raw!r}"


@pytest.mark.parametrize("raw", UNPARSABLE)
def test_unparsable_reply_is_a_parse_violation(host, raw):
    response, violations = _parse_and_validate(host, 6, raw, None)
    assert response is None
    assert len(violations) == 1 and violations[0].startswith("/ parse:")


def test_missing_reply_names_the_transport_refusal(host):
    _, violations = _parse_and_validate(host, 1, None, {"code": "HTTP_500", "message": "down"})
    assert violations == ("/ reply: HTTP_500: down",)


def test_valid_stage_6_reply_passes_the_same_validator(host):
    response, violations = _parse_and_validate(host, 6, _valid_stage_6(), None)
    assert violations == ()
    assert response["sections"][0]["name"] == "objections"


@pytest.mark.parametrize("stage", range(1, 9))
@pytest.mark.parametrize("raw", NON_OBJECTS + INCOMPLETE_OBJECTS + UNPARSABLE)
def test_invalid_reply_is_recorded_as_a_charged_failed_attempt(host, stage, raw):
    loop, records = _loop(host)
    result = loop._record("run", stage, f"run.r1.s{stage}.a1", raw, "raw.txt")
    assert isinstance(result, Ok)
    assert result.value.accepted is False
    assert len(records) == 1
    command = records[0]
    assert command["command"] == "record" and command["failed"] is True
    assert command["payload"]["violations"]
    assert "response" not in command["payload"] and "candidate" not in command["payload"]


def test_valid_critic_reply_is_recorded_bound_to_its_candidate(host):
    loop, records = _loop(host)
    result = loop._record("run", 6, "run.r1.s6.a1", _valid_stage_6(), "raw.txt")
    assert isinstance(result, Ok) and result.value.accepted is True
    assert records[0]["failed"] is False
    assert records[0]["payload"]["candidate_sha"] == FROZEN

"""Hostile text is refused by the bare OEARS router before stateful work."""

from __future__ import annotations

import json
from pathlib import Path

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    MAX_REFUSAL_BODY_BYTES,
    MAX_REQUEST_BODY_BYTES,
    REFUSAL_CONTENT_ENCODING_UNSUPPORTED,
    REFUSAL_REQUEST_TOO_LARGE,
    REFUSAL_TEXT_INVALID_UTF8,
    REFUSAL_TEXT_TOO_LARGE,
    IngressRefusal,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.entrypoints.research.http_api import (
    CompleteStageBody,
    configure_oears,
    create_research_router,
)


@pytest.fixture()
def client(tmp_path: Path) -> TestClient:
    configure_oears(
        store_root=tmp_path / "store",
        gateway=OearsLlmGateway.builtin(budget_microusd=1_000_000),
    )
    app = FastAPI()
    app.include_router(create_research_router())
    return TestClient(app, raise_server_exceptions=False)


def _create_job(client: TestClient) -> str:
    response = client.post(
        "/api/woland/research/jobs",
        json={"operator_id": "operator", "paper_stem": "paper"},
    )
    assert response.status_code == 200
    return response.json()["job"]["job_id"]


@pytest.mark.parametrize("size", [MAX_ADMITTED_TEXT_BYTES - 1, MAX_ADMITTED_TEXT_BYTES])
def test_proposal_at_or_below_the_text_ceiling_is_admitted(
    client: TestClient, size: int
) -> None:
    job_id = _create_job(client)
    response = client.post(
        f"/api/woland/research/jobs/{job_id}/propose",
        json={"proposal_text": "x" * size},
    )
    assert response.status_code == 200
    assert response.json()["job"]["state"] == "AWAITING_HUMAN"


def test_oversize_proposal_is_refused_before_job_mutation(client: TestClient) -> None:
    job_id = _create_job(client)
    marker = "OEARS-STATE-MUTATION-CANARY"
    response = client.post(
        f"/api/woland/research/jobs/{job_id}/propose",
        json={"proposal_text": marker + "x" * MAX_ADMITTED_TEXT_BYTES},
    )
    assert response.status_code == 413
    assert response.json()["refusal_code"] == REFUSAL_TEXT_TOO_LARGE
    assert marker not in response.text
    assert (
        client.get(f"/api/woland/research/jobs/{job_id}").json()["job"]["state"]
        == "DRAFT"
    )


def _candidate_body(size: int) -> bytes:
    payload = {"user": "ok", **{f"pad{i}": "" for i in range(5)}}
    base = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    fill = size - len(base)
    assert fill >= 0
    whole, remainder = divmod(fill, 5)
    for index in range(5):
        payload[f"pad{index}"] = "x" * (whole + (index < remainder))
    body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    assert len(body) == size
    assert all(len(payload[f"pad{i}"]) <= MAX_ADMITTED_TEXT_BYTES for i in range(5))
    return body


def test_request_body_ceiling_is_inclusive_and_exact(client: TestClient) -> None:
    at_limit = client.post(
        "/api/woland/research/candidate",
        content=_candidate_body(MAX_REQUEST_BODY_BYTES),
        headers={"content-type": "application/json"},
    )
    assert at_limit.status_code == 200

    over_limit = client.post(
        "/api/woland/research/candidate",
        content=_candidate_body(MAX_REQUEST_BODY_BYTES + 1),
        headers={"content-type": "application/json"},
    )
    assert over_limit.status_code == 413
    assert over_limit.json()["refusal_code"] == REFUSAL_REQUEST_TOO_LARGE


def test_unsupported_encoding_is_refused_without_reading(client: TestClient) -> None:
    response = client.post(
        "/api/woland/research/candidate",
        content=b"not decompressed",
        headers={"content-encoding": "gzip"},
    )
    assert response.status_code == 415
    assert response.json()["refusal_code"] == REFUSAL_CONTENT_ENCODING_UNSUPPORTED
    assert response.json()["observed_bytes"] == 0


def test_lone_surrogate_is_typed_and_not_echoed(client: TestClient) -> None:
    body = json.dumps({"user": "prefix\ud800secret"}).encode("utf-8")
    response = client.post(
        "/api/woland/research/candidate",
        content=body,
        headers={"content-type": "application/json"},
    )
    assert response.status_code == 413
    assert response.json()["refusal_code"] == REFUSAL_TEXT_INVALID_UTF8
    assert "secret" not in response.text
    assert len(response.content) < MAX_REFUSAL_BODY_BYTES


def test_nested_text_in_dto_lists_is_bounded() -> None:
    with pytest.raises(IngressRefusal) as caught:
        CompleteStageBody(residual_open_ids=["x" * (MAX_ADMITTED_TEXT_BYTES + 1)])
    assert caught.value.receipt.refusal_code == REFUSAL_TEXT_TOO_LARGE


def test_validation_error_does_not_echo_wrong_content_type(client: TestClient) -> None:
    marker = "OEARS-VALIDATION-ECHO-CANARY"
    response = client.post(
        "/api/woland/research/candidate",
        content=json.dumps({"user": marker}),
        headers={"content-type": "text/plain"},
    )
    assert response.status_code == 422
    assert marker not in response.text
    assert len(response.content) < MAX_REFUSAL_BODY_BYTES

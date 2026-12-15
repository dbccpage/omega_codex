"""FastAPI integration tests for POST /api/certify (the hot path over HTTP)."""

import importlib.util
import os
import sys

import pytest

_PY_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))


@pytest.fixture(scope="module")
def client():
    fastapi_testclient = pytest.importorskip("fastapi.testclient")
    sys.path[:0] = [_PY_ROOT, os.path.join(_PY_ROOT, "web_dashboard")]
    spec = importlib.util.spec_from_file_location(
        "dash_app", os.path.join(_PY_ROOT, "web_dashboard", "app.py")
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return fastapi_testclient.TestClient(mod.app)


def test_certify_text_clean(client):
    r = client.post(
        "/api/certify",
        json={
            "input_id": "api-clean",
            "mode": "text",
            "kind": "llm_response",
            "content": "The result is pi/4. Evidence: substitution over [0, pi/4].",
        },
    )
    assert r.status_code == 200
    j = r.json()
    assert j["authority"]["is_auth"] is False
    assert j["terminal_status"] in ("BoundaryChecked", "EvidenceOnly")


def test_certify_text_cot_refused(client):
    r = client.post(
        "/api/certify",
        json={
            "input_id": "api-cot",
            "mode": "text",
            "kind": "llm_response",
            "content": "<think>secret reasoning</think> The answer is 4.",
        },
    )
    j = r.json()
    assert j["authority"]["is_auth"] is False
    assert j["terminal_status"] in ("RedactedReasoning", "RefusedReasoningLeak")
    assert "<think>" not in str(j)  # raw CoT never returned


def test_certify_density_valid(client):
    r = client.post(
        "/api/certify",
        json={
            "input_id": "api-rho",
            "mode": "density",
            "matrix": [[0.6, 0.1], [0.1, 0.4]],
        },
    )
    j = r.json()
    assert j["qm"]["density_matrix_valid"] is True
    assert j["terminal_status"] == "QuantumPacketValid"
    assert j["authority"]["is_auth"] is False


def test_certify_channel_invalid(client):
    r = client.post(
        "/api/certify",
        json={
            "input_id": "api-chan",
            "mode": "channel",
            "kraus": [[[0.5, 0], [0, 0.5]]],
        },
    )
    j = r.json()
    assert j["qm"]["channel_valid"] is False
    assert j["terminal_status"] == "ChannelRefused"


def test_certify_epk_obstruction(client):
    r = client.post(
        "/api/certify",
        json={
            "input_id": "api-epk",
            "mode": "epk",
            "epk": {"left": {"eval": 1}, "right": {"eval": 1}, "global_eval": 0},
        },
    )
    j = r.json()
    assert j["epk"]["defects"]["delta_e"] == -1.0
    assert j["epk"]["authority"] is False
    assert j["authority"]["is_auth"] is False

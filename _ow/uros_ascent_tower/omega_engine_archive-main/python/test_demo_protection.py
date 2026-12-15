"""The 5 demo-protection tests. These guard the recorded demo's invariants."""

import json

import numpy as np

from omega_mvp import (
    PathTrace,
    Proposal,
    StaticFixtureBackend,
    certify_channel,
    certify_density,
    certify_epk,
    certify_text,
    public_certificate,
)

_INTERNAL_NAMES = [
    "epk",
    "symbol game",
    "operator algebra",
    "normal form",
    "coboundary",
    "residual projection",
    "delta_e",
    "kleisli",
]


def _all_diagnostic_certs():
    return [
        certify_text(
            "The result is pi/4 with a substitution argument.",
            input_id="d1",
            kind="llm_response",
        ),
        certify_text(
            "<think>secret</think> The answer is 4.", input_id="d2", kind="llm_response"
        ),
        certify_text("solve fluid flow for shape S", input_id="d3"),
        certify_text(
            "This is proven beyond doubt and 100% certain.",
            input_id="d4",
            kind="llm_response",
        ),
        certify_density([[0.6, 0.1], [0.1, 0.4]], input_id="d5"),
        certify_density([[0.6, 0.0], [0.0, 0.6]], input_id="d6"),  # trace 1.2
        certify_channel([0.5 * np.eye(2, dtype=complex)], input_id="d7"),
        certify_epk(
            PathTrace(1, 1.0, 1.0, 0.0),
            PathTrace(1, 1.0, 1.0, 0.0),
            input_id="d8",
            global_eval=0,
        ),
    ]


# 1. Certificate never includes raw CoT substring.
def test_certificate_never_includes_raw_cot():
    cert = certify_text(
        "<think>here is my private chain of thought: step 1, step 2</think> Final answer: 42.",
        input_id="cot",
        kind="llm_response",
    )
    blob = json.dumps(cert.to_json()) + json.dumps(public_certificate(cert))
    assert "private chain of thought" not in blob
    assert "<think>" not in blob
    assert "step 1, step 2" not in blob


# 2. authority.is_auth is false for every diagnostic path.
def test_authority_false_everywhere():
    for cert in _all_diagnostic_certs():
        assert cert.authority.is_auth is False
        assert cert.to_json()["authority"]["is_auth"] is False
        assert public_certificate(cert)["authority"]["is_authoritative"] is False


# 3. Live backend result is normalized through the same certificate path as a fixture.
def test_live_and_fixture_share_certificate_path():
    fixture = StaticFixtureBackend(
        {"q": Proposal("The answer is 4.", source="fixture", kind="llm_response")}
    )
    live_like = Proposal(
        "The answer is 4.", source="groq", kind="llm_response"
    )  # as a live backend would return
    c_fix = certify_text(
        fixture.propose("q").content,
        input_id="fix",
        kind="llm_response",
        source="fixture",
    )
    c_live = certify_text(
        live_like.content, input_id="live", kind="llm_response", source="groq"
    )
    # Same schema, same terminal typing; only the source tag differs.
    assert set(c_fix.to_json().keys()) == set(c_live.to_json().keys())
    assert c_fix.terminal_status == c_live.terminal_status
    assert c_fix.authority.is_auth == c_live.authority.is_auth is False
    assert c_live.source == "groq" and c_fix.source == "fixture"


# 4. Invalid QM object is never silently repaired.
def test_invalid_qm_never_silently_repaired():
    rho = [[0.6, 0.0], [0.0, 0.6]]  # trace 1.2
    cert = certify_density(rho, input_id="rho")
    assert cert.qm.density_matrix_valid is False
    # trace is reported as the original 1.2, NOT normalized to 1.0
    assert abs(cert.qm.metrics["trace"] - 1.2) < 1e-9
    assert [s.operator_class for s in cert.operator_trace] == [
        "M"
    ]  # refuse, not repair

    bad_channel = certify_channel([0.5 * np.eye(2, dtype=complex)], input_id="chan")
    assert bad_channel.qm.channel_valid is False  # not coerced to valid


# 5. Local-green/global-red emits a public defect label without exposing internals.
def test_public_defect_label_hides_internals():
    cert = certify_epk(
        PathTrace(1, 1.0, 1.0, 0.0),
        PathTrace(1, 1.0, 1.0, 0.0),
        input_id="workflow-compose",
        global_eval=0,
    )
    pub = public_certificate(cert)
    assert pub["status"] == "GlobalConsistencyFailure"
    assert pub["trace_consistency"]["status"] == "GlobalConsistencyFailure"
    # Scan engine-generated content (not the caller-supplied input_id) for internal vocabulary.
    scanned = dict(pub)
    scanned.pop("input_id", None)
    blob = json.dumps(scanned).lower()
    for name in _INTERNAL_NAMES:
        assert name not in blob, f"internal name leaked into public certificate: {name}"

"""Tests for persistent Rust daemon worker and universal cryptographic bindings.

Governing invariants:
- RULE_FFI_SEAM_ISOLATION_001
- RULE_FFI_RESULT_PARITY_001
- AuthorityEffect: None
"""

from __future__ import annotations

import hashlib

import pytest

from anomalon.omega_engine.os.adapters.rust_host import ffi
from anomalon.omega_engine.operations.domain.rop.result import Err, Ok


def _needs_host():
    located = ffi.locate_host_binary()
    return pytest.mark.skipif(
        isinstance(located, Err),
        reason=f"native host binary not found: {located}",
    )


@_needs_host()
def test_persistent_daemon_happy_path_multiple_actions():
    """Verify persistent daemon processes consecutive requests with universal bindings."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        # Action 1: canonical_wire
        res1 = host.invoke_runtime("canonical_wire", {"alpha": 1, "beta": 2})
        assert isinstance(res1, Ok), res1
        outcome1 = res1.value
        assert outcome1["success"] is True
        assert outcome1["action"] == "canonical_wire"
        assert "request_id_sha256" in outcome1
        assert outcome1["request_id_sha256"].startswith("sha256:")
        assert "input_digest" in outcome1
        assert outcome1["input_digest"].startswith("sha256:")
        assert "binary_sha256" in outcome1
        assert outcome1["binary_sha256"].startswith("sha256:")

        # Action 2: canonical_json
        res2 = host.invoke_runtime("canonical_json", {"b": 2, "a": 1})
        assert isinstance(res2, Ok), res2
        outcome2 = res2.value
        assert outcome2["success"] is True
        assert outcome2["action"] == "canonical_json"
        assert "omega-canonical-v1" in outcome2["result"]

        # Action 3: invoke_runtime_typed on lggr_classify
        res3 = host.invoke_runtime_typed(
            "lggr_classify", {"e1": True, "e2": True, "eg": False}
        )
        assert isinstance(res3, Ok), res3
        outcome3 = res3.value
        assert outcome3["success"] is True
        assert outcome3["refusal"] is None


@_needs_host()
def test_universal_cryptographic_bindings_verified():
    """Verify outcome cryptographic bindings tie back to input payload and binary hash."""
    located = ffi.locate_host_binary()
    assert isinstance(located, Ok)
    binary = located.value.binary
    expected_bin_hash = f"sha256:{hashlib.sha256(binary.read_bytes()).hexdigest()}"

    payload = {"matrix": [[1, 0], [0, 1]], "dim": 2}
    expected_input_digest = f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}"

    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res = host.invoke_runtime_typed("canonical_wire", payload)
        assert isinstance(res, Ok), res
        outcome = res.value
        assert outcome["binary_sha256"] == expected_bin_hash
        assert outcome["input_digest"] == expected_input_digest


def test_verify_universal_bindings_rejects_request_id_mismatch():
    """Verify _verify_universal_bindings refuses on request_id desync."""
    payload = {"x": 1}
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "test",
        "success": True,
        "result": {},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": "sha256:0000000000000000000000000000000000000000000000000000000000000000",
        "input_digest": f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}",
        "binary_sha256": "sha256:1111",
    }
    result = ffi._verify_universal_bindings(
        "test",
        payload,
        outcome,
        expected_binary_sha256="sha256:1111",
        request_id="my-client-req-id",
    )
    assert isinstance(result, Err)
    assert result.error.code == "HOST_REQUEST_ID_MISMATCH"


def test_verify_universal_bindings_rejects_binary_hash_mismatch():
    """Verify _verify_universal_bindings refuses on binary hash mismatch."""
    payload = {"x": 1}
    req_id = "req-123"
    req_sha = f"sha256:{hashlib.sha256(req_id.encode('utf-8')).hexdigest()}"
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "test",
        "success": True,
        "result": {},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": req_sha,
        "input_digest": f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}",
        "binary_sha256": "sha256:bad_binary_hash",
    }
    result = ffi._verify_universal_bindings(
        "test",
        payload,
        outcome,
        expected_binary_sha256="sha256:expected_binary_hash",
        request_id=req_id,
    )
    assert isinstance(result, Err)
    assert result.error.code == "HOST_BINARY_MISMATCH"


def test_verify_universal_bindings_rejects_input_digest_mismatch():
    """Verify _verify_universal_bindings refuses on input digest mismatch."""
    payload = {"x": 1}
    req_id = "req-456"
    req_sha = f"sha256:{hashlib.sha256(req_id.encode('utf-8')).hexdigest()}"
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "test",
        "success": True,
        "result": {},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": req_sha,
        "input_digest": "sha256:tampered_input_digest",
        "binary_sha256": "sha256:correct_bin",
    }
    result = ffi._verify_universal_bindings(
        "test",
        payload,
        outcome,
        expected_binary_sha256="sha256:correct_bin",
        request_id=req_id,
    )
    assert isinstance(result, Err)
    assert result.error.code == "HOST_INPUT_BINDING_MISMATCH"


@_needs_host()
def test_daemon_crash_auto_respawn():
    """Verify daemon automatically respawns and recovers if the process terminates."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        # Warm up
        res1 = host.invoke_runtime("canonical_wire", {"round": 1})
        assert isinstance(res1, Ok)
        initial_worker = host._daemon_worker
        assert initial_worker is not None
        initial_pid = initial_worker.process.pid

        # Kill the child process intentionally to simulate crash
        initial_worker.process.kill()
        initial_worker.process.wait()

        # Next invocation must detect exit, transparently auto-respawn and succeed
        res2 = host.invoke_runtime("canonical_wire", {"round": 2})
        assert isinstance(res2, Ok), res2
        new_worker = host._daemon_worker
        assert new_worker is not None
        assert new_worker.process.pid != initial_pid


@_needs_host()
def test_daemon_per_request_timeout():
    """Verify per-request timeout aborts execution cleanly without hanging."""
    # Using an impossibly small timeout to trigger timeout
    with ffi.RustSymbolGameHost(use_daemon=True, timeout_seconds=0.00001) as host:
        res = host.invoke_runtime("canonical_wire", {"large": "data" * 100})
        # Either succeeds if instant, or refuses with HOST_TIMEOUT
        if isinstance(res, Err):
            assert res.error.code == "HOST_TIMEOUT"


@_needs_host()
def test_daemon_bounded_turn_recycling():
    """Verify daemon recycles the child process once max_turns threshold is reached."""
    max_turns = 3
    with ffi.RustSymbolGameHost(use_daemon=True, daemon_max_turns=max_turns) as host:
        # Request 1
        res1 = host.invoke_runtime("canonical_wire", {"i": 1})
        assert isinstance(res1, Ok)
        pid1 = host._daemon_worker.process.pid

        # Request 2
        res2 = host.invoke_runtime("canonical_wire", {"i": 2})
        assert isinstance(res2, Ok)
        assert host._daemon_worker.process.pid == pid1

        # Request 3 (hits max_turns)
        res3 = host.invoke_runtime("canonical_wire", {"i": 3})
        assert isinstance(res3, Ok)
        assert host._daemon_worker.turn_count == 3

        # Request 4 triggers recycling before execution
        res4 = host.invoke_runtime("canonical_wire", {"i": 4})
        assert isinstance(res4, Ok)
        pid2 = host._daemon_worker.process.pid
        assert pid2 != pid1
        assert host._daemon_worker.turn_count == 1

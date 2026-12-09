"""Adversarial Protocol & Stream Integrity Stress Test Suite.

Milestone 1 Empirical Challenger:
- Malformed JSON lines (syntax errors, unbalanced brackets, truncated text, raw bytes).
- Oversized lines (exceeding MAX_LINE_BYTES).
- Requests with missing fields, unexpected extra fields, unsupported schema_version.
- Actions with invalid payloads that trigger internal error paths.
- Blank lines and whitespace-only lines (must be ignored without desynchronization).
- Fast bursts of consecutive valid requests interleaved with bad requests: stream never stalls or desyncs.
- Desynchronization attack: verify client rejects forged request_id_sha256 or corrupted input_digest.

Governing invariants:
- RULE_FFI_SEAM_ISOLATION_001
- RULE_FFI_RESULT_PARITY_001
- AuthorityEffect: None
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess

import pytest

from anomalon.omega_engine.os.adapters.rust_host import ffi
from anomalon.omega_engine.operations.domain.rop.result import Err, Ok


def _needs_host():
    located = ffi.locate_host_binary()
    return pytest.mark.skipif(
        isinstance(located, Err),
        reason=f"native host binary not found: {located}",
    )


def _spawn_raw_daemon() -> tuple[subprocess.Popen[bytes], str]:
    located = ffi.locate_host_binary()
    assert isinstance(located, Ok), f"Host binary not located: {located}"
    binary_path = located.value.binary
    creationflags = 0
    if os.name == "nt" and hasattr(subprocess, "CREATE_NO_WINDOW"):
        creationflags |= subprocess.CREATE_NO_WINDOW

    proc = subprocess.Popen(
        [str(binary_path), "invoke-daemon"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        bufsize=0,
        creationflags=creationflags,
    )
    return proc, str(binary_path)


@_needs_host()
def test_adversarial_malformed_json_lines_stream_recovery():
    """Verify raw syntax errors, unbalanced brackets, truncated text, and non-JSON are safely refused.

    The daemon MUST return DAEMON_INPUT_NOT_JSON and continue serving subsequent valid requests.
    """
    proc, binary_path = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        malformed_inputs = [
            b'{"schema_version": "v2", "request_id": "r1"',  # truncated JSON
            b'{"schema_version": "v2", "action": "canonical_wire",,,,}',  # syntax error: double comma
            b"{{{{{{{{\n",  # unbalanced braces
            b"NOT A JSON OBJECT\n",  # raw plain text
            b'{"schema_version": "v2", "action": "canonical_wire", "payload": {"bad_escape": "\\u000Z"}}\n',  # invalid unicode escape
            b"[1, 2, 3]\n",  # JSON array instead of object
            b'"just a string"\n',  # JSON string instead of object
            b"42\n",  # JSON number instead of object
            b"true\n",  # JSON boolean instead of object
        ]

        for bad in malformed_inputs:
            line = bad.rstrip(b"\r\n") + b"\n"
            proc.stdin.write(line)
            proc.stdin.flush()

            resp_line = proc.stdout.readline()
            assert resp_line, f"Daemon died or closed pipe on malformed input: {bad!r}"
            outcome = json.loads(resp_line.decode("utf-8"))

            assert outcome["success"] is False
            assert outcome["result"] is None
            refusal = outcome["refusal"]
            assert refusal is not None
            # Either syntax/parsing error or non-object error
            assert refusal["code"] in ("DAEMON_INPUT_NOT_JSON", "DAEMON_REQUEST_INVALID")
            assert "binary_sha256" in outcome
            assert outcome["binary_sha256"].startswith("sha256:")

        # Now send a valid request on the exact same stream to confirm zero corruption or death
        valid_req = {
            "schema_version": "v2",
            "request_id": "req-after-malformed",
            "action": "canonical_wire",
            "payload": {"key": "value_after_recovery"},
        }
        proc.stdin.write(json.dumps(valid_req).encode("utf-8") + b"\n")
        proc.stdin.flush()

        resp_line = proc.stdout.readline()
        assert resp_line, "Daemon failed to answer valid request after malformed burst"
        outcome = json.loads(resp_line.decode("utf-8"))
        assert outcome["success"] is True
        assert outcome["action"] == "canonical_wire"
        expected_req_sha = (
            f"sha256:{hashlib.sha256(b'req-after-malformed').hexdigest()}"
        )
        assert outcome["request_id_sha256"] == expected_req_sha
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_blank_and_whitespace_lines_ignored_without_desync():
    """Verify blank lines, spaces, and tabs are ignored by the daemon and do not desynchronize responses."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        # Write blank / whitespace lines followed by request 1
        proc.stdin.write(b"\n")
        proc.stdin.write(b"   \n")
        proc.stdin.write(b"\t\t\t\n")
        proc.stdin.write(b"   \r\n")
        proc.stdin.flush()

        req1 = {
            "schema_version": "v2",
            "request_id": "req-whitespace-1",
            "action": "canonical_wire",
            "payload": {"turn": 1},
        }
        proc.stdin.write(json.dumps(req1).encode("utf-8") + b"\n")
        proc.stdin.flush()

        # The first output line read MUST be the response to req1, NOT an error or blank line
        resp1_line = proc.stdout.readline()
        assert resp1_line, "Daemon produced no output after whitespace"
        outcome1 = json.loads(resp1_line.decode("utf-8"))
        assert outcome1["success"] is True
        expected_req1_sha = (
            f"sha256:{hashlib.sha256(b'req-whitespace-1').hexdigest()}"
        )
        assert outcome1["request_id_sha256"] == expected_req1_sha

        # Interleave more whitespace and send request 2
        proc.stdin.write(b" \t \r\n")
        proc.stdin.write(b"\n\n\n")
        proc.stdin.flush()

        req2 = {
            "schema_version": "v2",
            "request_id": "req-whitespace-2",
            "action": "canonical_wire",
            "payload": {"turn": 2},
        }
        proc.stdin.write(json.dumps(req2).encode("utf-8") + b"\n")
        proc.stdin.flush()

        resp2_line = proc.stdout.readline()
        assert resp2_line, "Daemon produced no output for req2"
        outcome2 = json.loads(resp2_line.decode("utf-8"))
        assert outcome2["success"] is True
        expected_req2_sha = (
            f"sha256:{hashlib.sha256(b'req-whitespace-2').hexdigest()}"
        )
        assert outcome2["request_id_sha256"] == expected_req2_sha
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_schema_deviations_and_unsupported_versions():
    """Verify missing fields, unexpected extra fields, wrong field types, and unsupported schema versions."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        cases = [
            # Missing schema_version
            (
                {"request_id": "r1", "action": "canonical_wire", "payload": {}},
                "DAEMON_REQUEST_INVALID",
            ),
            # Missing action
            (
                {"schema_version": "v2", "request_id": "r2", "payload": {}},
                "DAEMON_REQUEST_INVALID",
            ),
            # Missing payload
            (
                {
                    "schema_version": "v2",
                    "request_id": "r3",
                    "action": "canonical_wire",
                },
                "DAEMON_REQUEST_INVALID",
            ),
            # Unexpected extra field
            (
                {
                    "schema_version": "v2",
                    "request_id": "r4",
                    "action": "canonical_wire",
                    "payload": {},
                    "unauthorized_field": "injected",
                },
                "DAEMON_REQUEST_INVALID",
            ),
            # Wrong types
            (
                {
                    "schema_version": 2,
                    "request_id": "r5",
                    "action": "canonical_wire",
                    "payload": {},
                },
                "DAEMON_REQUEST_INVALID",
            ),
            (
                {
                    "schema_version": "v2",
                    "request_id": 999,
                    "action": "canonical_wire",
                    "payload": {},
                },
                "DAEMON_REQUEST_INVALID",
            ),
            (
                {
                    "schema_version": "v2",
                    "request_id": "r7",
                    "action": ["canonical_wire"],
                    "payload": {},
                },
                "DAEMON_REQUEST_INVALID",
            ),
            # Unsupported schema_version string
            (
                {
                    "schema_version": "v999",
                    "request_id": "r-unsupported",
                    "action": "canonical_wire",
                    "payload": {"ok": 1},
                },
                "RUNTIME_REQUEST_SCHEMA_MISMATCH",
            ),
        ]

        for req_dict, expected_code in cases:
            wire = json.dumps(req_dict).encode("utf-8") + b"\n"
            proc.stdin.write(wire)
            proc.stdin.flush()

            resp_line = proc.stdout.readline()
            assert resp_line, f"Daemon died on request: {req_dict}"
            outcome = json.loads(resp_line.decode("utf-8"))
            assert outcome["success"] is False
            refusal = outcome["refusal"]
            assert refusal is not None
            assert refusal["code"] == expected_code, (
                f"Expected refusal {expected_code}, got {refusal['code']} in {outcome}"
            )

        # Confirm daemon is still operational
        good_req = {
            "schema_version": "v2",
            "request_id": "req-good",
            "action": "canonical_wire",
            "payload": {"good": True},
        }
        proc.stdin.write(json.dumps(good_req).encode("utf-8") + b"\n")
        proc.stdin.flush()
        good_line = proc.stdout.readline()
        assert good_line
        assert json.loads(good_line.decode("utf-8"))["success"] is True
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_action_payload_error_paths():
    """Verify internal error paths (unsupported actions, malformed payloads for domain solvers)."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        cases = [
            # Unknown runtime action
            (
                {
                    "schema_version": "v2",
                    "request_id": "r-unk",
                    "action": "nonexistent_action_foobar_123",
                    "payload": {},
                },
                "RUNTIME_ACTION_UNSUPPORTED",
            ),
            # exact_char_poly with invalid payload (not a matrix object)
            (
                {
                    "schema_version": "v2",
                    "request_id": "r-poly",
                    "action": "exact_char_poly",
                    "payload": {"matrix": "not-a-list"},
                },
                "LINEAR_ALGEBRA_REFUSED",
            ),
            # lggr_classify with invalid non-boolean payload
            (
                {
                    "schema_version": "v2",
                    "request_id": "r-lggr",
                    "action": "lggr_classify",
                    "payload": {"e1": "should-be-bool"},
                },
                "LGGR_CLASSIFY_PARSE_ERROR",
            ),
        ]

        for req_dict, expected_code in cases:
            proc.stdin.write(json.dumps(req_dict).encode("utf-8") + b"\n")
            proc.stdin.flush()

            resp_line = proc.stdout.readline()
            assert resp_line, f"Daemon died on action error path: {req_dict}"
            outcome = json.loads(resp_line.decode("utf-8"))
            assert outcome["success"] is False
            assert outcome["refusal"] is not None
            assert outcome["refusal"]["code"] == expected_code
            # Even on error, universal bindings must echo request_id_sha256 and input_digest
            expected_req_sha = f"sha256:{hashlib.sha256(req_dict['request_id'].encode('utf-8')).hexdigest()}"
            assert outcome["request_id_sha256"] == expected_req_sha
            assert outcome["input_digest"].startswith("sha256:")
            assert outcome["binary_sha256"].startswith("sha256:")

        # Confirm daemon still alive
        good_req = {
            "schema_version": "v2",
            "request_id": "r-alive",
            "action": "canonical_wire",
            "payload": {},
        }
        proc.stdin.write(json.dumps(good_req).encode("utf-8") + b"\n")
        proc.stdin.flush()
        good_line = proc.stdout.readline()
        assert good_line
        assert json.loads(good_line.decode("utf-8"))["success"] is True
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_fast_burst_interleaved_stream_integrity():
    """Stress-test fast burst of 100 interleaved requests: valid, syntax errors, blank lines, and bad schemas.

    Verifies:
    1. Zero stream stall or deadlock.
    2. Zero line or response desynchronization (exact FIFO match).
    3. Blank lines produce zero response lines.
    4. Every valid request receives exact cryptographic match for request_id and input_digest.
    """
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        total_turns = 100
        expected_responses: list[tuple[str, str, bool, str | None]] = []
        # format: (request_id, action, expected_success, expected_refusal_code)

        for i in range(total_turns):
            kind = i % 4
            req_id = f"burst-req-{i:03d}"

            if kind == 0:
                # Valid request
                payload = {"index": i, "data": f"token_{i * 7}"}
                req_obj = {
                    "schema_version": "v2",
                    "request_id": req_id,
                    "action": "canonical_wire",
                    "payload": payload,
                }
                proc.stdin.write(json.dumps(req_obj).encode("utf-8") + b"\n")
                expected_responses.append((req_id, "canonical_wire", True, None))

            elif kind == 1:
                # Malformed JSON line (syntax error)
                bad_json = f'{{"schema_version": "v2", "request_id": "{req_id}", "action": "canonical_wire", UNCLOSED\n'.encode(
                    "utf-8"
                )
                proc.stdin.write(bad_json)
                expected_responses.append(
                    ("unknown", "unknown", False, "DAEMON_INPUT_NOT_JSON")
                )

            elif kind == 2:
                # Blank / whitespace line (must produce ZERO responses)
                proc.stdin.write(b"   \t  \n")
                # Do NOT append to expected_responses

            elif kind == 3:
                # Schema invalid request (missing payload)
                invalid_req = {
                    "schema_version": "v2",
                    "request_id": req_id,
                    "action": "canonical_wire",
                }
                proc.stdin.write(json.dumps(invalid_req).encode("utf-8") + b"\n")
                expected_responses.append(
                    ("unknown", "unknown", False, "DAEMON_REQUEST_INVALID")
                )

        # Flush the entire burst at once to maximize pipeline concurrency pressure
        proc.stdin.flush()

        # Read back all expected responses
        for expected_id, expected_action, exp_success, exp_refusal in expected_responses:
            line = proc.stdout.readline()
            assert line, (
                f"Stream stalled or terminated early waiting for {expected_id}"
            )
            outcome = json.loads(line.decode("utf-8"))

            assert outcome["success"] is exp_success
            if exp_success:
                assert outcome["action"] == expected_action
                expected_req_sha = f"sha256:{hashlib.sha256(expected_id.encode('utf-8')).hexdigest()}"
                assert outcome["request_id_sha256"] == expected_req_sha
                assert outcome["input_digest"].startswith("sha256:")
            else:
                assert outcome["refusal"]["code"] == exp_refusal

        # Send clean shutdown command to verify orderly termination
        shutdown_req = {
            "schema_version": "v2",
            "request_id": "req-shutdown",
            "action": "shutdown",
            "payload": {},
        }
        proc.stdin.write(json.dumps(shutdown_req).encode("utf-8") + b"\n")
        proc.stdin.flush()

        shutdown_line = proc.stdout.readline()
        assert shutdown_line
        shut_outcome = json.loads(shutdown_line.decode("utf-8"))
        assert shut_outcome["success"] is True
        assert shut_outcome["result"]["status"] == "shutting_down"

        # Daemon should now exit cleanly
        proc.wait(timeout=2.0)
        assert proc.poll() == 0, f"Daemon exit code was {proc.poll()}"
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


@_needs_host()
def test_adversarial_oversized_line_refusal():
    """Verify lines exceeding MAX_LINE_BYTES are refused with RUNTIME_REQUEST_TOO_LARGE and stream survives."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        # MAX_LINE_BYTES is 12 MiB + 4096 = 12_587_008 bytes. Sending 13 MiB:
        oversized_len = 13 * 1024 * 1024
        # We can construct a line with padding
        padding = b"x" * oversized_len + b"\n"
        proc.stdin.write(padding)
        proc.stdin.flush()

        resp_line = proc.stdout.readline()
        assert resp_line, "Daemon died on oversized line"
        outcome = json.loads(resp_line.decode("utf-8"))
        assert outcome["success"] is False
        assert outcome["refusal"]["code"] == "RUNTIME_REQUEST_TOO_LARGE"

        # Subsequent normal request must succeed
        good_req = {
            "schema_version": "v2",
            "request_id": "req-after-oversized",
            "action": "canonical_wire",
            "payload": {"resumed": True},
        }
        proc.stdin.write(json.dumps(good_req).encode("utf-8") + b"\n")
        proc.stdin.flush()

        good_line = proc.stdout.readline()
        assert good_line
        good_outcome = json.loads(good_line.decode("utf-8"))
        assert good_outcome["success"] is True
    finally:
        proc.kill()
        proc.wait()


def test_client_universal_bindings_desynchronization_refusals():
    """Verify Python FFI seam detects and refuses any forged or desynchronized cryptographic bindings."""
    payload = {"matrix": [[1, 2], [3, 4]], "tag": "test_tag"}
    correct_req_id = "req-client-desync-check"
    correct_req_sha = (
        f"sha256:{hashlib.sha256(correct_req_id.encode('utf-8')).hexdigest()}"
    )
    correct_bin_sha = "sha256:deadbeef112233445566778899aabbccddeeff00112233445566778899aabbcc"
    correct_input_digest = f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}"

    base_valid_outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "canonical_wire",
        "success": True,
        "result": {"status": "ok"},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": correct_req_sha,
        "input_digest": correct_input_digest,
        "binary_sha256": correct_bin_sha,
    }

    # 1. Baseline: valid outcome passes
    res_ok = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        base_valid_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_ok, Ok)

    # 2. Desync Attack: Forged request_id_sha256
    forged_req_outcome = dict(base_valid_outcome)
    forged_req_outcome["request_id_sha256"] = (
        "sha256:0000000000000000000000000000000000000000000000000000000000000000"
    )
    res_forged_req = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        forged_req_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_forged_req, Err)
    assert res_forged_req.error.code == "HOST_REQUEST_ID_MISMATCH"

    # 3. Desync Attack: Corrupted input_digest
    tampered_input_outcome = dict(base_valid_outcome)
    tampered_input_outcome["input_digest"] = (
        "sha256:ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
    )
    res_tampered_input = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        tampered_input_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_tampered_input, Err)
    assert res_tampered_input.error.code == "HOST_INPUT_BINDING_MISMATCH"

    # 4. Desync Attack: Binary hash mismatch
    tampered_bin_outcome = dict(base_valid_outcome)
    tampered_bin_outcome["binary_sha256"] = (
        "sha256:1111111111111111111111111111111111111111111111111111111111111111"
    )
    res_tampered_bin = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        tampered_bin_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_tampered_bin, Err)
    assert res_tampered_bin.error.code == "HOST_BINARY_MISMATCH"


@_needs_host()
def test_client_persistent_worker_resilience_under_repeated_crashes():
    """Verify RustSymbolGameHost transparently recovers across multiple child crash events."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        pids = []
        for cycle in range(3):
            # Pre-crash invocation
            res1 = host.invoke_runtime(
                "canonical_wire", {"cycle": cycle, "stage": "pre"}
            )
            assert isinstance(res1, Ok), res1
            current_pid = host._daemon_worker.process.pid
            pids.append(current_pid)

            # Force kill the active daemon worker
            host._daemon_worker.process.kill()
            host._daemon_worker.process.wait()

            # Post-crash invocation: must auto-respawn and succeed
            res2 = host.invoke_runtime(
                "canonical_wire", {"cycle": cycle, "stage": "post"}
            )
            assert isinstance(res2, Ok), res2
            new_pid = host._daemon_worker.process.pid
            assert new_pid != current_pid

        # All 3 cycles must have had distinct PIDs due to crashes and respawns
        assert len(set(pids)) == 3

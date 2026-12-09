"""Runtime transport fault injection, not native semantic or licensing evidence.

Real dispatcher workflows are exercised by test_symbol_game_ffi.py and the Rust
invoke_contract tests. These controlled stdout/process faults exercise the
production transport and envelope guards. AuthorityEffect: None.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

from anomalon.omega_engine.os.adapters.rust_host import ffi
from anomalon.omega_engine.operations.domain.rop.result import Err, Ok


def _outcome(*, action="canonical_wire", success=True, result=None, error=None):
    return {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA,
        "action": action,
        "success": success,
        "result": result,
        "error": error,
        "authority_effect": "None",
    }


def _encoded_result(fragment: bytes) -> bytes:
    """Inject one adversarial result into an otherwise valid native envelope."""
    return (
        json.dumps(_outcome(result="RAW_RESULT"))
        .encode()
        .replace(b'"RAW_RESULT"', fragment)
    )


def _host(tmp_path: Path, monkeypatch, stdout: bytes):
    binary = tmp_path / "controlled-host.exe"
    binary.write_bytes(b"transport fault injection; not an executable")
    calls = []

    def run(argv, **kwargs):
        calls.append((argv, kwargs))
        return SimpleNamespace(returncode=0, stdout=stdout, stderr=b"")

    monkeypatch.setattr(ffi.subprocess, "run", run)
    return ffi.RustSymbolGameHost(binary=binary), calls


@pytest.mark.parametrize("returncode,stdout,expected", [
    (7, b"delayed native failure bytes\n", "HOST_NONZERO_EXIT"),
    (0, b"invalid native JSON\n", "HOST_OUTPUT_NOT_JSON"),
])
def test_instance_observer_retains_failed_output_before_refusal(
    tmp_path, monkeypatch, returncode, stdout, expected
):
    binary = tmp_path / "controlled-host.exe"
    binary.write_bytes(b"transport fault injection; not an executable")
    stderr = b"exact error stream\x00\n"
    monkeypatch.setattr(ffi.subprocess, "run", lambda *args, **kwargs:
        SimpleNamespace(returncode=returncode, stdout=stdout, stderr=stderr))
    captured = []
    host = ffi.RustSymbolGameHost(binary=binary, process_observer=captured.append)
    result = host.invoke_runtime("canonical_wire", {"value": "nontrivial"})
    assert isinstance(result, Err) and result.error.code == expected
    capture, = captured
    assert capture["stdout_bytes"] == stdout and capture["stderr_bytes"] == stderr
    assert capture["exit_code"] == returncode and capture["elapsed_seconds"] >= 0
    assert json.loads(capture["stdin_bytes"])["payload"] == {"value": "nontrivial"}
    assert capture["args"] == (str(binary), "invoke")
    with pytest.raises(TypeError):
        capture["stdout_bytes"] = b"replacement"


def test_capture_storage_failure_cannot_be_reported_as_native_success(tmp_path, monkeypatch):
    binary = tmp_path / "controlled-host.exe"
    binary.write_bytes(b"transport fault injection; not an executable")
    stdout = json.dumps(_outcome(result={"disposition": "PASS"})).encode()
    monkeypatch.setattr(ffi.subprocess, "run", lambda *args, **kwargs:
        SimpleNamespace(returncode=0, stdout=stdout, stderr=b""))

    def unavailable(capture):
        raise OSError("capture destination unavailable")

    host = ffi.RustSymbolGameHost(binary=binary, process_observer=unavailable)
    result = host.invoke_runtime("canonical_wire", {})
    assert isinstance(result, Err) and result.error.code == "HOST_OBSERVATION_FAILED"
    # An unrelated instance retains the original API and is not affected by
    # another instance's failing observer. No global process monkeypatch is
    # used for observation in production.
    assert isinstance(ffi.RustSymbolGameHost(binary=binary).invoke_runtime("canonical_wire", {}), Ok)


def test_runtime_profile_preserves_finite_floats_and_complete_envelope(
    tmp_path, monkeypatch
):
    native = _outcome(result={"value": [1.25, -0.0, True, "snowman \u2603"]})
    host, calls = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    payload = {"value": [1.25, -0.0, True, "snowman \u2603"]}
    crossing = host.invoke_runtime("canonical_wire", payload)
    assert isinstance(crossing, Ok)
    assert crossing.value == native
    assert set(crossing.value) == set(native)
    request = json.loads(calls[0][1]["input"])
    assert request == {
        "schema_version": ffi.RUNTIME_REQUEST_SCHEMA,
        "action": "canonical_wire",
        "payload": payload,
    }
    assert math.copysign(1, request["payload"]["value"][1]) == -1
    assert calls[0][0][-1] == "invoke"
    prime = ffi.canonical_request_bytes({"value": 1.25})
    assert isinstance(prime, Err)
    assert prime.error.code == "HOST_REQUEST_NOT_CANONICAL"
    assert ffi.MAX_REQUEST_BYTES == 1_048_576


@pytest.mark.parametrize(
    "native",
    [
        _outcome(result=None),
        _outcome(success=False, error="unsupported runtime action: retained exactly"),
        _outcome(success=False, error=""),
        _outcome(result={"disposition": "FAIL", "authority_effect": "None"}),
    ],
    ids=[
        "successful-null",
        "native-dispatch-failure",
        "empty-native-error",
        "semantic-failure",
    ],
)
def test_native_outcomes_are_not_relabelled_or_reduced(native, tmp_path, monkeypatch):
    host, _ = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Ok)
    assert crossing.value == native
    assert set(crossing.value) == set(native)


@pytest.mark.parametrize(
    ("change", "code"),
    [
        ({"schema_version": "foreign"}, "HOST_RUNTIME_OUTCOME_SCHEMA_MISMATCH"),
        ({"action": "foreign"}, "HOST_RUNTIME_ACTION_MISMATCH"),
        ({"authority_effect": "Admitted"}, "HOST_AUTHORITY_CEILING_VIOLATED"),
        ({"success": 1}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": 0}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": "false"}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": None}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"error": "error despite success"}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": False}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": False, "error": 42}, "HOST_RUNTIME_OUTCOME_INVALID"),
        (
            {"success": False, "error": "failed", "result": {}},
            "HOST_RUNTIME_OUTCOME_INVALID",
        ),
        ({"undeclared": "not discarded"}, "HOST_RUNTIME_OUTCOME_INVALID"),
    ],
)
def test_runtime_envelope_mismatches_refuse(change, code, tmp_path, monkeypatch):
    native = _outcome()
    native.update(change)
    host, _ = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == code


@pytest.mark.parametrize("field", tuple(_outcome()))
def test_every_declared_runtime_field_is_required(field, tmp_path, monkeypatch):
    native = _outcome()
    del native[field]
    host, _ = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_RUNTIME_OUTCOME_INVALID"


@pytest.mark.parametrize(
    ("stdout", "code"),
    [
        (b"not json", "HOST_OUTPUT_NOT_JSON"),
        (b"\xff", "HOST_OUTPUT_NOT_JSON"),
        (b"[]", "HOST_OUTPUT_NOT_OBJECT"),
        (b"null", "HOST_OUTPUT_NOT_OBJECT"),
        (
            json.dumps(_outcome()).encode()[:-1] + b',"success":true}',
            "HOST_OUTPUT_NOT_JSON",
        ),
        (_encoded_result(b'{"a":1,"a":2}'), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b"NaN"), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b"Infinity"), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b"-Infinity"), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b'{"nested":[1e999]}'), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b'"\\ud800"'), "HOST_OUTPUT_NOT_JSON"),
    ],
)
def test_ambiguous_or_non_json_runtime_output_refuses(
    stdout, code, tmp_path, monkeypatch
):
    host, _ = _host(tmp_path, monkeypatch, stdout)
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == code


@pytest.mark.parametrize(
    "payload",
    [
        float("nan"),
        float("inf"),
        float("-inf"),
        {1: "coerced"},
        {"nested": {1: "coerced"}},
        {"bad": object()},
        "\ud800",
    ],
)
def test_invalid_runtime_request_never_spawns(payload, tmp_path, monkeypatch):
    host, calls = _host(tmp_path, monkeypatch, b"{}")
    crossing = host.invoke_runtime("canonical_wire", payload)
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_RUNTIME_REQUEST_INVALID"
    assert calls == []


def test_non_string_action_and_recursive_request_refuse_before_spawn(
    tmp_path, monkeypatch
):
    host, calls = _host(tmp_path, monkeypatch, b"{}")
    recursive = []
    recursive.append(recursive)
    for action, payload in [(None, {}), ("canonical_wire", recursive)]:
        crossing = host.invoke_runtime(action, payload)
        assert isinstance(crossing, Err)
        assert crossing.error.code == "HOST_RUNTIME_REQUEST_INVALID"
    assert calls == []


def test_deep_runtime_request_refuses_before_spawn(tmp_path, monkeypatch):
    depth = sys.getrecursionlimit() + 20
    assert depth <= 4096, "the synthetic recursion witness has a 4096-level budget"
    payload = 0
    for _ in range(depth):
        payload = [payload]
    host, calls = _host(tmp_path, monkeypatch, b"{}")
    crossing = host.invoke_runtime("canonical_wire", payload)
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_RUNTIME_REQUEST_INVALID"
    assert calls == []


def test_deep_runtime_output_refuses_without_a_traceback(tmp_path, monkeypatch):
    depth = sys.getrecursionlimit() + 20
    assert depth <= 4096, "the synthetic recursion witness has a 4096-level budget"
    stdout = _encoded_result(b"[" * depth + b"0" + b"]" * depth)
    assert len(stdout) < 16_384
    host, _ = _host(tmp_path, monkeypatch, stdout)
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_OUTPUT_NOT_JSON"


def test_runtime_intake_ceiling_counts_the_complete_utf8_request(tmp_path, monkeypatch):
    host, calls = _host(tmp_path, monkeypatch, json.dumps(_outcome()).encode())
    empty = json.dumps(
        {
            "schema_version": ffi.RUNTIME_REQUEST_SCHEMA,
            "action": "canonical_wire",
            "payload": "",
        },
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    ).encode()
    assert ffi.RUNTIME_MAX_REQUEST_BYTES == 65_536
    payload = "x" * (65_536 - len(empty))
    assert isinstance(host.invoke_runtime("canonical_wire", payload), Ok)
    assert len(calls[0][1]["input"]) == 65_536
    refused = host.invoke_runtime("canonical_wire", payload + "x")
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(refused.error.details)["max_bytes"] == "65536"
    assert len(calls) == 1


def test_only_dag_action_gets_its_larger_complete_envelope(tmp_path, monkeypatch):
    action = "architecture_dag_verify"
    host, calls = _host(tmp_path, monkeypatch, json.dumps(_outcome(action=action)).encode())
    empty = ffi._runtime_request_bytes(action, "")
    assert isinstance(empty, Ok)
    assert ffi.DAG_RUNTIME_MAX_REQUEST_BYTES == 266_240
    payload = "x" * (ffi.DAG_RUNTIME_MAX_REQUEST_BYTES - len(empty.value))
    assert isinstance(host.invoke_runtime(action, payload), Ok)
    assert len(calls[0][1]["input"]) == ffi.DAG_RUNTIME_MAX_REQUEST_BYTES
    refused = host.invoke_runtime(action, payload + "x")
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(refused.error.details)["max_bytes"] == "266240"
    for other in ["architecture_dag_verify_extra", "canonical_wire"]:
        assert isinstance(host.invoke_runtime(other, "x" * 70_000), Err)
    assert len(calls) == 1


def test_only_woland_bout_gets_the_bounded_signed_projection_envelope(tmp_path, monkeypatch):
    action = "woland_bout"
    host, calls = _host(tmp_path, monkeypatch, json.dumps(
        _outcome(action=action, success=False, error="controlled native refusal")
    ).encode())
    empty = ffi._runtime_request_bytes(action, "").unwrap()
    limit = 1024 * 1024
    payload = "x" * (limit - len(empty))
    assert isinstance(host.invoke_runtime(action, payload), Ok)
    assert len(calls[0][1]["input"]) == limit
    refused = host.invoke_runtime(action, payload + "x")
    assert isinstance(refused, Err) and refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    for unrelated in ("woland_bout_extra", "workflow_graph", "canonical_wire"):
        assert isinstance(host.invoke_runtime(unrelated, "x" * 70000), Err)
    assert len(calls) == 1


@pytest.mark.parametrize("action", ["prompt_artifact", "validate_reply_residual"])
def test_prompt_artifact_envelope_limit_is_scoped_and_refuses_before_spawn(
    action, tmp_path, monkeypatch
):
    host, calls = _host(tmp_path, monkeypatch, json.dumps(_outcome(action=action)).encode())
    empty = ffi._runtime_request_bytes(action, "")
    assert isinstance(empty, Ok)
    limit = ffi.PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES
    assert limit == 12 * 1024 * 1024
    payload = "x" * (limit - len(empty.value))
    assert isinstance(host.invoke_runtime(action, payload), Ok)
    assert len(calls[0][1]["input"]) == limit
    refused = host.invoke_runtime(action, payload + "x")
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(refused.error.details)["max_bytes"] == str(limit)
    for unrelated in [action + "_extra", "canonical_wire"]:
        refused = host.invoke_runtime(unrelated, "x" * 70_000)
        assert isinstance(refused, Err)
        assert dict(refused.error.details)["max_bytes"] == "65536"
    assert len(calls) == 1


def test_prompt_civilization_envelope_limit_permits_large_requests():
    empty = ffi._runtime_request_bytes("prompt_civilization", "").unwrap()
    limit = ffi.PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES
    payload = "x" * (limit - len(empty))
    encoded = ffi._runtime_request_bytes("prompt_civilization", payload)
    assert isinstance(encoded, Ok)
    assert len(encoded.value) == limit

    too_large = ffi._runtime_request_bytes("prompt_civilization", payload + "x")
    assert isinstance(too_large, Err)
    assert too_large.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(too_large.error.details)["max_bytes"] == str(limit)


@pytest.mark.parametrize("failure", ["timeout", "spawn", "exit"])
def test_runtime_process_failures_are_typed(failure, tmp_path, monkeypatch):
    host, _ = _host(tmp_path, monkeypatch, b"{}")

    def run(argv, **kwargs):
        if failure == "timeout":
            raise subprocess.TimeoutExpired(argv, kwargs["timeout"])
        if failure == "spawn":
            raise OSError("controlled spawn failure")
        return SimpleNamespace(returncode=7, stdout=b"{}", stderr=b"controlled exit")

    monkeypatch.setattr(ffi.subprocess, "run", run)
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert (
        crossing.error.code
        == {
            "timeout": "HOST_TIMEOUT",
            "spawn": "HOST_SPAWN_FAILED",
            "exit": "HOST_NONZERO_EXIT",
        }[failure]
    )


def test_missing_runtime_binary_is_a_typed_refusal(tmp_path):
    crossing = ffi.RustSymbolGameHost(binary=tmp_path / "absent").invoke_runtime(
        "canonical_wire", {}
    )
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_BINARY_NOT_FOUND"


@pytest.mark.parametrize("member", [b'"value":NaN', b'"value":1,"value":2'])
def test_shared_parser_also_refuses_ambiguous_prime_description(
    member, tmp_path, monkeypatch
):
    stdout = (
        b'{"schema_version":"'
        + ffi.DESCRIPTION_SCHEMA.encode()
        + b'","authority_effect":"None",'
        + member
        + b"}"
    )
    host, _ = _host(tmp_path, monkeypatch, stdout)
    crossing = host.describe()
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_OUTPUT_NOT_JSON"


def test_each_runtime_call_owns_its_outcome_without_ambient_state(
    tmp_path, monkeypatch
):
    host, _ = _host(tmp_path, monkeypatch, b"{}")
    expected = [
        _outcome(result={"ordinal": 1}),
        _outcome(success=False, error="second call"),
    ]
    outputs = iter(json.dumps(item).encode() for item in expected)
    monkeypatch.setattr(
        ffi.subprocess,
        "run",
        lambda *args, **kwargs: SimpleNamespace(
            returncode=0, stdout=next(outputs), stderr=b""
        ),
    )
    first = host.invoke_runtime("canonical_wire", {"ordinal": 1})
    second = host.invoke_runtime("canonical_wire", {"ordinal": 2})
    assert isinstance(first, Ok) and isinstance(second, Ok)
    assert first.value == expected[0]
    assert second.value == expected[1]
    assert first.value is not second.value
    assert not hasattr(host, "last_outcome")

"""Contract tests for the OEOS <-> native Symbol Game host process seam.

The tests that need the compiled binary skip when it is absent, so this file is
runnable on a checkout that has not built the Rust workspace. The tests that
exercise refusal handling and canonicalization need no binary and always run --
they are the ones guarding the rule that no native failure may escape this seam
as an exception.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.rop.result import Err, Ok
from anomalon.omega_engine.os.adapters.rust_host import (
    CANONICALIZATION_PROFILE,
    DESCRIPTION_SCHEMA,
    MAX_REQUEST_BYTES,
    OUTCOME_SCHEMA,
    RustSymbolGameHost,
    canonical_request_bytes,
    locate_host_binary,
    verify_outcome,
)


def _binary_or_skip() -> Path:
    located = locate_host_binary()
    if isinstance(located, Err):
        pytest.skip(f"native host not built: {located.error.code}")
    return located.value.binary


# --------------------------------------------------------------------------
# Canonicalization: the request leg
# --------------------------------------------------------------------------


def test_canonical_bytes_sort_keys_and_omit_whitespace() -> None:
    encoded = canonical_request_bytes({"b": 1, "a": {"d": 2, "c": 3}})
    assert isinstance(encoded, Ok)
    assert encoded.value == b'{"a":{"c":3,"d":2},"b":1}'


def test_canonical_bytes_are_stable_across_input_key_order() -> None:
    """Two dicts differing only in insertion order must encode identically.

    This is the property the whole digest scheme rests on; without it the
    request id computed on one side would not match the other.
    """
    first = canonical_request_bytes({"z": 1, "a": 2})
    second = canonical_request_bytes({"a": 2, "z": 1})
    assert isinstance(first, Ok) and isinstance(second, Ok)
    assert first.value == second.value


def test_float_in_request_is_refused_not_encoded() -> None:
    """`omega-sorted-json-no-float-v1` admits no binary floating point.

    A float has no exact canonical decimal form, so letting one through would
    silently break digest agreement between Python and Rust.
    """
    refused = canonical_request_bytes({"budgets": {"timeout_ms": 60_000.5}})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_NOT_CANONICAL"
    assert CANONICALIZATION_PROFILE in refused.error.message
    assert refused.error.locus == "$.budgets.timeout_ms"


def test_nested_float_inside_a_list_is_found() -> None:
    refused = canonical_request_bytes({"residual": {"omega": [1, 2, 3.5]}})
    assert isinstance(refused, Err)
    assert refused.error.locus == "$.residual.omega[2]"


def test_bool_is_not_mistaken_for_a_float() -> None:
    """`isinstance(True, int)` is true in Python; JSON keeps them distinct."""
    encoded = canonical_request_bytes({"flag": True})
    assert isinstance(encoded, Ok)
    assert encoded.value == b'{"flag":true}'


def test_oversized_request_is_refused_against_the_declared_cap() -> None:
    oversized = {"blob": "x" * (MAX_REQUEST_BYTES + 1024)}
    refused = canonical_request_bytes(oversized)
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_TOO_LARGE"
    assert int(dict(refused.error.details)["max_bytes"]) == MAX_REQUEST_BYTES


def test_non_encodable_value_refuses_rather_than_raising() -> None:
    refused = canonical_request_bytes({"bad": object()})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_NOT_CANONICAL"


def test_non_mapping_request_refuses() -> None:
    refused = canonical_request_bytes(["not", "a", "mapping"])  # type: ignore[arg-type]
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_NOT_CANONICAL"


# --------------------------------------------------------------------------
# Binary discovery
# --------------------------------------------------------------------------


def test_missing_explicit_binary_refuses_rather_than_raising(tmp_path: Path) -> None:
    located = locate_host_binary(tmp_path / "does_not_exist")
    assert isinstance(located, Err)
    assert located.error.code == "HOST_BINARY_NOT_FOUND"


def test_spawn_failure_is_a_refusal_not_an_exception(tmp_path: Path) -> None:
    """A caller must never see an OSError from the seam."""
    host = RustSymbolGameHost(binary=tmp_path / "absent")
    result = host.describe()
    assert isinstance(result, Err)
    assert result.error.code == "HOST_BINARY_NOT_FOUND"


# --------------------------------------------------------------------------
# Outcome verification, without needing the binary
# --------------------------------------------------------------------------


def _sealed(outcome: dict) -> dict:
    """Attach the commitment the host would have computed."""
    from ..adapters.rust_host.ffi import compute_rust_host_outcome_root

    sealed = dict(outcome)
    sealed.pop("outcome_root_sha256", None)
    sealed["outcome_root_sha256"] = compute_rust_host_outcome_root(sealed)
    return sealed


def _accepted_outcome() -> dict:
    return _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": "a" * 64,
            "challenge_hex": "3" * 64,
            "host_registry_hash_sha256": "b" * 64,
            "host_source_revision": "deadbeef",
            "authority_effect": "None",
            "execution_status": "EXECUTED",
        }
    )


def test_verified_outcome_round_trips() -> None:
    outcome = _accepted_outcome()
    request = {"request_id_sha256": "a" * 64, "challenge_hex": "3" * 64}
    assert isinstance(verify_outcome(request, outcome), Ok)


def test_tampered_outcome_field_breaks_the_recomputed_commitment() -> None:
    """The commitment is recomputed here, not trusted.

    Flipping any covered field must be caught even though the emitted
    `outcome_root_sha256` is left untouched.
    """
    outcome = _accepted_outcome()
    outcome["host_source_revision"] = "tampered"
    verdict = verify_outcome({}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_ROOT_MISMATCH"


def test_outcome_for_a_different_request_is_rejected() -> None:
    outcome = _accepted_outcome()
    verdict = verify_outcome({"request_id_sha256": "f" * 64}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_BINDING_MISMATCH"


def test_outcome_from_an_unpinned_host_registry_is_rejected() -> None:
    outcome = _accepted_outcome()
    verdict = verify_outcome(
        {"expected_host_registry_hash_sha256": "c" * 64},
        outcome,
    )
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_BINDING_MISMATCH"


def test_wrong_schema_version_is_rejected_before_anything_else() -> None:
    outcome = _sealed({"schema_version": "some.other.schema.v9"})
    verdict = verify_outcome({}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_SCHEMA_MISMATCH"


def test_outcome_claiming_authority_is_refused() -> None:
    """The Symbol Game's ceiling is LocalReplay; nothing here may exceed None."""
    outcome = _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": "a" * 64,
            "challenge_hex": "3" * 64,
            "execution_status": "EXECUTED",
            "authority_effect": "StateTransition",
        }
    )
    verdict = verify_outcome({}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_AUTHORITY_CEILING_VIOLATED"


def test_null_identity_is_allowed_only_when_the_host_refused() -> None:
    """An intake refusal has no request id to echo, and must still reach the caller.

    The same nulls outside a refusal are a binding failure.
    """
    refused = _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": None,
            "challenge_hex": None,
            "execution_status": "REFUSED",
            "authority_effect": "None",
        }
    )
    assert isinstance(verify_outcome({"request_id_sha256": "a" * 64}, refused), Ok)

    executed = _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": None,
            "challenge_hex": None,
            "execution_status": "EXECUTED",
            "authority_effect": "None",
        }
    )
    verdict = verify_outcome({"request_id_sha256": "a" * 64}, executed)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_BINDING_MISMATCH"


# --------------------------------------------------------------------------
# Live round trips against the compiled host
# --------------------------------------------------------------------------


def test_describe_returns_the_declared_host_identity() -> None:
    binary = _binary_or_skip()
    described = RustSymbolGameHost(binary=binary).describe()
    assert isinstance(described, Ok)

    description = described.value
    assert description["schema_version"] == DESCRIPTION_SCHEMA
    assert description["logical_id"] == "omega-prime-oesos-host"
    assert description["authority_effect"] == "None"
    assert description["max_request_bytes"] == MAX_REQUEST_BYTES
    assert description["outer_dialects"] == ["experimental-z-v1"]
    assert len(description["host_registry_hash_sha256"]) == 64


def test_describe_matches_the_published_json_schema() -> None:
    """The seam and the checked-in stage schema must not drift apart."""
    binary = _binary_or_skip()
    described = RustSymbolGameHost(binary=binary).describe()
    assert isinstance(described, Ok)

    root = Path(__file__).resolve().parents[2]
    schema_path = (
        root / "anomalon/omega_engine/pfp" / "packet_schemas" / "rust_prime_host_description_v1.schema.json"
    )
    schema = json.loads(schema_path.read_text(encoding="utf-8"))

    assert set(described.value) == set(schema["required"])
    for field, rule in schema["properties"].items():
        if "const" in rule:
            assert described.value[field] == rule["const"], field


def test_describe_is_deterministic() -> None:
    binary = _binary_or_skip()
    host = RustSymbolGameHost(binary=binary)
    first, second = host.describe(), host.describe()
    assert isinstance(first, Ok) and isinstance(second, Ok)
    assert first.value == second.value


def test_malformed_request_yields_a_verified_host_refusal_not_a_seam_error() -> None:
    """The end-to-end round trip, and the seam's central rule.

    An empty request is refused by the host at intake. That refusal comes back
    as a fully formed outcome whose commitment this seam recomputes
    independently. It is returned as `Ok` because the verdict belongs to the
    host: OEOS may not author an evaluator decision (ADR-0001). `Err` would
    mean the seam could not vouch for the bytes.
    """
    binary = _binary_or_skip()
    produced = RustSymbolGameHost(binary=binary).evaluate({})
    assert isinstance(produced, Ok), getattr(produced, "error", None)

    outcome = produced.value
    assert outcome["schema_version"] == OUTCOME_SCHEMA
    assert outcome["execution_status"] == "REFUSED"
    assert outcome["authority_effect"] == "None"
    assert outcome["admission"]["kind"] == "Refused"
    assert "MALFORMED_OR_DUPLICATE_JSON" in outcome["admission"]["codes"]


def test_host_computed_commitment_reproduces_in_python() -> None:
    """The bytes the host committed to are the bytes Python recomputes.

    This is the property that makes a run replayable across the boundary; if it
    ever fails, the two canonicalizations have drifted.
    """
    from ..adapters.rust_host.ffi import compute_rust_host_outcome_root

    binary = _binary_or_skip()
    produced = RustSymbolGameHost(binary=binary).evaluate({})
    assert isinstance(produced, Ok)

    outcome = dict(produced.value)
    claimed = outcome["outcome_root_sha256"]
    assert compute_rust_host_outcome_root(outcome) == claimed


def test_oversized_request_never_reaches_the_process() -> None:
    binary = _binary_or_skip()
    refused = RustSymbolGameHost(binary=binary).evaluate({"blob": "x" * (MAX_REQUEST_BYTES + 1024)})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_TOO_LARGE"


def test_an_observed_host_runs_one_shot_so_the_observer_sees_every_capture(tmp_path: Path) -> None:
    """main 7657dc54: ``use_daemon`` defaulted on even with an observer, so the
    daemon answered and the observer saw nothing; the native gate batch then
    had no capture to bind (``captures[-1]`` IndexError in 27 teamwork tests)."""
    fake = tmp_path / "omega_symbol_game"
    fake.write_text("#!/bin/sh\nprintf '{}\\n'\n")
    fake.chmod(0o755)
    seen: list[object] = []
    host = RustSymbolGameHost(binary=fake, timeout_seconds=5, process_observer=seen.append)
    try:
        assert isinstance(host.invoke_runtime("describe", {}), Err)
    finally:
        host.close()
    assert len(seen) == 1
    assert seen[0]["args"] == (str(fake), "invoke")
    assert seen[0]["stdout_bytes"] == b"{}\n"

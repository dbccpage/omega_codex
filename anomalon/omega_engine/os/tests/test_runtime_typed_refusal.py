"""The v2 runtime envelope carries a typed native refusal. AuthorityEffect: None.

A v2 request (``omega.symbol-game.runtime-request.v2``) runs the same action as
v1 and answers with ``refusal {code, message, locus, details}`` in place of the
v1 ``error`` string. A native refusal stays ``Ok`` evidence; only transport and
envelope failures are ``Err``.
"""

from __future__ import annotations

import json
import subprocess

import pytest

from anomalon.omega_engine.os.adapters.rust_host import ffi
from anomalon.omega_engine.operations.domain.rop.result import Err, Ok

LOCATED = ffi.locate_host_binary()
needs_host = pytest.mark.skipif(
    isinstance(LOCATED, Err), reason="native Symbol Game host is not built"
)


def _v2(**overrides):
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "lggr_classify",
        "success": False,
        "result": None,
        "refusal": {
            "code": "LGGR_REFUSED",
            "message": "bad payload",
            "locus": "omega_symbol_game::invoke::lggr::lggr_classify",
            "details": {"code_source": "adapter", "error": "bad payload"},
        },
        "authority_effect": "None",
    }
    outcome.update(overrides)
    return outcome


def test_a_well_formed_v2_refusal_is_ok_evidence() -> None:
    verified = ffi._verify_runtime_outcome_v2("lggr_classify", _v2())
    assert isinstance(verified, Ok)
    refusal = ffi.native_refusal(verified.value)
    assert refusal is not None
    assert refusal.code == "LGGR_REFUSED"
    assert refusal.locus == "omega_symbol_game::invoke::lggr::lggr_classify"
    assert dict(refusal.details)["code_source"] == "adapter"


@pytest.mark.parametrize(
    "overrides",
    [
        {"error": "v1 field"},
        {"schema_version": ffi.RUNTIME_OUTCOME_SCHEMA},
        {"action": "other_action"},
        {"authority_effect": "Grant"},
        {"success": 0},
        {"refusal": None},
        {"refusal": {"code": "X_Y", "message": "m", "locus": "l"}},
        {"refusal": {"code": "", "message": "m", "locus": "l", "details": {}}},
        {"result": {"partial": True}},
        {"success": True, "result": {}},
    ],
)
def test_a_malformed_v2_envelope_is_err(overrides) -> None:
    outcome = _v2(**overrides)
    if "error" in overrides:
        outcome = {**_v2(), "error": "v1 field"}
    assert isinstance(ffi._verify_runtime_outcome_v2("lggr_classify", outcome), Err)


def test_a_v2_success_has_no_refusal() -> None:
    outcome = _v2(success=True, result={"class": "x"}, refusal=None)
    verified = ffi._verify_runtime_outcome_v2("lggr_classify", outcome)
    assert isinstance(verified, Ok)
    assert ffi.native_refusal(verified.value) is None


@needs_host
def test_the_host_answers_v2_with_the_same_result_as_v1() -> None:
    host = ffi.RustSymbolGameHost()
    payload = {"e1": True, "e2": True, "eg": False}
    v1 = host.invoke_runtime("lggr_classify", payload)
    v2 = host.invoke_runtime_typed("lggr_classify", payload)
    assert isinstance(v1, Ok) and isinstance(v2, Ok)
    assert v2.value["success"] is True
    assert v2.value["result"] == v1.value["result"]
    assert v2.value["refusal"] is None


@needs_host
def test_the_host_types_a_native_failure() -> None:
    host = ffi.RustSymbolGameHost()
    crossed = host.invoke_runtime_typed("no_such_action", {})
    assert isinstance(crossed, Ok), crossed
    refusal = ffi.native_refusal(crossed.value)
    assert refusal is not None
    assert refusal.code == "RUNTIME_ACTION_UNSUPPORTED"
    assert dict(refusal.details)["code_source"] == "dispatcher"


@needs_host
def test_the_published_contract_lists_both_envelopes() -> None:
    completed = subprocess.run(
        [str(LOCATED.value.binary), "--describe-runtime"],
        capture_output=True, timeout=60, check=True,
    )
    schemas = json.loads(completed.stdout)["runtime_schemas"]
    assert schemas["request"] == [ffi.RUNTIME_REQUEST_SCHEMA, ffi.RUNTIME_REQUEST_SCHEMA_V2]
    assert schemas["outcome"] == [ffi.RUNTIME_OUTCOME_SCHEMA, ffi.RUNTIME_OUTCOME_SCHEMA_V2]

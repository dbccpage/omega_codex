"""A malformed native envelope is a typed refusal, never a KeyError. AuthorityEffect: None."""
from __future__ import annotations

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain import native


class _Port:
    def __init__(self, response):
        self.response = response

    def invoke_runtime_with_file(self, action, payload, *, file_action):
        return self.response


MALFORMED = (
    {},
    {"success": True},
    {"success": True, "result": {}},
    {"success": True, "result": {"refusal": None}},
    {"success": True, "result": "not a mapping"},
    {"success": True, "result": {"refusal": {"code": "X"}}},
    {"success": False},
)


@pytest.mark.parametrize("envelope", MALFORMED)
def test_malformed_envelope_returns_typed_refusal(envelope):
    result = native.invoke(_Port(Ok(envelope)), "op")
    assert isinstance(result, Err)
    assert result.error.code in {"WOLAND_NATIVE_OUTCOME_INVALID", "WOLAND_NATIVE_DISPATCH_FAILED"}
    assert result.error.locus == "omega_engine_woland.domain.native"


def test_non_mapping_envelope_returns_typed_refusal():
    result = native.invoke(_Port(Ok([1, 2])), "op")
    assert isinstance(result, Err)
    assert result.error.code == "WOLAND_NATIVE_OUTCOME_INVALID"


def test_well_formed_envelope_still_succeeds():
    ok = {"success": True, "result": {"refusal": None, "outcome": 3}}
    assert native.invoke(_Port(Ok(ok)), "op").value == 3

"""Woland native wire decoding through a supplied domain port. AuthorityEffect: None."""

from __future__ import annotations

import json
from dataclasses import asdict, is_dataclass
from fractions import Fraction
from typing import Any, Mapping, Protocol

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result


class NativeOperationPort(Protocol):
    """A supplied support transport; domain code never acquires a host."""

    def invoke_runtime_with_file(
        self, action: str, payload: Any, *, file_action: str
    ) -> Result[Mapping[str, Any], Refusal]: ...


_DEFAULT_NATIVE_SUPPORT_PORT: NativeOperationPort | None = None


def register_native_support_port(port: NativeOperationPort) -> None:
    """Bind the outer layer's support transport for domain projections."""
    global _DEFAULT_NATIVE_SUPPORT_PORT
    _DEFAULT_NATIVE_SUPPORT_PORT = port


def get_native_support_port() -> NativeOperationPort:
    if _DEFAULT_NATIVE_SUPPORT_PORT is None:
        raise ValueError("NATIVE_SUPPORT_PORT_UNREGISTERED: no native support port is registered")
    return _DEFAULT_NATIVE_SUPPORT_PORT


def _invalid(message: str) -> Err[Refusal]:
    return Err(Refusal("WOLAND_NATIVE_OUTCOME_INVALID", message, __name__))


def invoke(native_port: NativeOperationPort, /, operation: str, **payload: Any) -> Result[Any, Refusal]:
    response = native_port.invoke_runtime_with_file(
        "woland_support", {"operation": operation, **payload}, file_action="woland_support_file"
    )
    return decode_reply(response)


def decode_reply(response: Result[Mapping[str, Any], Refusal]) -> Result[Any, Refusal]:
    """Decode a `{refusal, outcome}` runtime reply into the railway type."""
    if isinstance(response, Err):
        return response
    envelope = response.value
    if not isinstance(envelope, Mapping) or "success" not in envelope:
        return _invalid("the native envelope is not a mapping with a 'success' field")
    if not envelope["success"]:
        return Err(Refusal("WOLAND_NATIVE_DISPATCH_FAILED", str(envelope.get("error")), __name__))
    reply = envelope.get("result")
    if not isinstance(reply, Mapping) or "refusal" not in reply:
        return _invalid("the native envelope result is not a mapping with a 'refusal' field")
    error = reply["refusal"]
    if error is not None:
        if not isinstance(error, Mapping) or "code" not in error or "message" not in error:
            return _invalid("the native refusal lacks 'code' or 'message'")
        return Err(Refusal(error["code"], error["message"], error.get("locus", __name__)))
    if "outcome" not in reply:
        return _invalid("the native envelope result has neither a refusal nor an 'outcome'")
    return Ok(reply["outcome"])


def value(native_port: NativeOperationPort, /, operation: str, **payload: Any) -> Any:
    result = invoke(native_port, operation, **payload)
    if isinstance(result, Err):
        error = result.error
        if error.code == "WOLAND_EVIDENCE_TYPE_ERROR":
            raise TypeError(error.message)
        raise ValueError(error.message)
    return result.value


def wire_json(value: Any) -> str:
    def wire(item):
        if isinstance(item, Fraction):
            return str(item)
        if is_dataclass(item):
            return wire(asdict(item))
        if isinstance(item, dict):
            return {key: wire(v) for key, v in item.items()}
        if isinstance(item, (tuple, list)):
            return [wire(v) for v in item]
        return item

    return json.dumps(wire(value), ensure_ascii=False)

"""C005 decode-control checks evaluated by the native host. AuthorityEffect: None.

The three checks (consistency certificate, cycle repair, answer shape) are decided by
``omega_certifiers::c005_decode_checks`` through the runtime actions
``c005_verify_consistency``, ``c005_verify_cycle_repair`` and ``c005_validate_schema``.
This module only encodes the arguments as a tagged value tree, which keeps dict order and
type names so the native messages match the retired Python rule, and decodes the answer.
A host failure raises :class:`DecodeCheckUnavailable`; nothing is checked in Python.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_operations.domain.rop.result import Err
from omega_engine_pfp.domain.bounded_contexts.verification.decode_controls.checkers import (
    CheckResult,
)
from omega_engine_pfp.domain.errors.exceptions import RefusalError

CONSISTENCY_ACTION = "c005_verify_consistency"
CYCLE_REPAIR_ACTION = "c005_verify_cycle_repair"
SCHEMA_ACTION = "c005_validate_schema"

_EXACT = (type(None), bool, int, float, str, list, tuple, dict)


class DecodeCheckUnavailable(RefusalError):
    """The native check could not be run; no result was decided."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code = code


def wire_value(value: Any) -> dict[str, Any]:
    """Tag one caller value for ``c005_decode_checks::PyValue``."""
    kind = type(value)
    if value is None:
        node: dict[str, Any] = {"k": "none"}
    elif kind is bool:
        node = {"k": "bool", "v": value}
    elif isinstance(value, int):
        node = {"k": "int", "v": str(int(value))}
    elif isinstance(value, float):
        node = {"k": "float", "v": float.__repr__(value)}
    elif isinstance(value, str):
        node = {"k": "str", "v": str.__str__(value)}
    elif isinstance(value, (list, tuple)):
        node = {
            "k": "tuple" if isinstance(value, tuple) else "list",
            "v": [wire_value(item) for item in value],
        }
    elif isinstance(value, dict):
        node = {"k": "dict", "v": [[wire_value(k), wire_value(v)] for k, v in value.items()]}
    else:
        return {"k": "other", "type": repr(kind), "str": str(value), "repr": repr(value)}
    if kind not in _EXACT:
        node["type"] = repr(kind)
    return node


def _decide(action: str, arguments: Mapping[str, Any]) -> Mapping[str, Any]:
    from omega_engine_pfp.ffi import get_default_host

    try:
        payload = {name: wire_value(value) for name, value in arguments.items()}
        outcome = get_default_host().invoke_runtime(action, payload)
    except (OSError, RuntimeError, ValueError, TypeError, RecursionError) as exc:
        raise DecodeCheckUnavailable("DECODE_CHECK_UNAVAILABLE", str(exc)) from exc
    if isinstance(outcome, Err):
        raise DecodeCheckUnavailable("DECODE_CHECK_UNAVAILABLE", outcome.error.code)
    native = outcome.value
    result = native.get("result")
    if native.get("success") is not True or not isinstance(result, dict):
        raise DecodeCheckUnavailable(
            "DECODE_CHECK_UNAVAILABLE", str(native.get("error") or "no result")
        )
    return result


def _check(result: Mapping[str, Any]) -> CheckResult:
    cost = result["calculated_cost"]
    return CheckResult(
        is_valid=result["is_valid"],
        is_optimal=result["is_optimal"],
        calculated_cost=None if cost is None else int(cost),
        error_message=result["error_message"],
    )


def verify_consistency_certificate(edges: Any, verdict: Any, certificate: Any) -> CheckResult:
    """Native verification of a consistency verdict and its potential certificate."""
    return _check(
        _decide(
            CONSISTENCY_ACTION,
            {"edges": edges, "verdict": verdict, "certificate": certificate},
        )
    )


def verify_cycle_repair(
    original_claims: Any, weights: Any, repaired_claims: Any, declared_cost: Any
) -> CheckResult:
    """Native verification of a cycle repair, its declared cost and its optimality."""
    return _check(
        _decide(
            CYCLE_REPAIR_ACTION,
            {
                "original_claims": original_claims,
                "weights": weights,
                "repaired_claims": repaired_claims,
                "declared_cost": declared_cost,
            },
        )
    )


def validate_json_schema(obj: Any, schema_name: Any) -> tuple[bool, str | None]:
    """Native answer-shape screen: ``(True, None)`` or ``(False, reason)``."""
    result = _decide(SCHEMA_ACTION, {"obj": obj, "schema_name": schema_name})
    return result["valid"], result["reason"]


__all__ = [
    "DecodeCheckUnavailable",
    "validate_json_schema",
    "verify_consistency_certificate",
    "verify_cycle_repair",
    "wire_value",
]

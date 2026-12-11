"""Woland domain laws answered by the native ``woland_domain`` action.

AuthorityEffect: None. The residual laws, the licensing boundary and the
research policy live in ``omega_woland::residual_licensing`` and
``omega_woland::research_policy``. This module only shapes the request and
decodes the answer. A host failure or a rule refusal is raised as
:class:`WolandDomainError` with its stable code; nothing is decided in Python.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from omega_engine_operations.domain.rop.result import Err

from .native import decode_reply, get_native_support_port

ACTION = "woland_domain"


class WolandDomainError(ValueError):
    """A typed refusal from the native domain laws, or their absence."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


def exact_text(value: Any) -> str:
    """The wire text of one number: no arithmetic, the native side parses it exactly."""
    if type(value) is int:
        return str(value)
    if type(value) is float:
        return repr(value)
    if type(value) is Fraction:
        return f"{value.numerator}/{value.denominator}"
    raise WolandDomainError("WOLAND_DOMAIN_NUMBER_INVALID", f"not a number: {type(value).__name__}")


def optional_text(value: Any) -> str | None:
    return None if value is None else exact_text(value)


def domain_value(operation: str, /, **payload: Any) -> Any:
    """Answer one native domain operation, or raise its typed refusal."""
    port = get_native_support_port()
    response = port.invoke_runtime_with_file(
        ACTION, {"operation": operation, **payload}, file_action=ACTION
    )
    reply = decode_reply(response)
    if isinstance(reply, Err):
        raise WolandDomainError(reply.error.code, reply.error.message)
    return reply.value

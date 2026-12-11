"""Sovereign In-Code Contract Engine for Python.

AuthorityEffect: None.

Provides lightweight, native in-code contract decorators, type-state wrappers,
and strict Pydantic v2 schemas to eliminate redundant, bloated external meta-files.
"""

from __future__ import annotations

import functools
import inspect
from dataclasses import dataclass
from enum import Enum
from typing import Any, Callable, Dict, Generic, Optional, TypeVar

from pydantic import BaseModel, ConfigDict


class ViolationKind(str, Enum):
    PRECONDITION = "PRECONDITION_VIOLATION"
    POSTCONDITION = "POSTCONDITION_VIOLATION"
    INVARIANT = "INVARIANT_VIOLATION"
    TYPE_STATE = "TYPE_STATE_VIOLATION"


class ContractViolationError(Exception):
    """Raised fail-closed when an in-code contract predicate fails."""

    def __init__(
        self,
        kind: ViolationKind,
        expression: str,
        message: str,
        contract_id: str,
        context: Optional[Dict[str, Any]] = None,
    ) -> None:
        self.kind = kind
        self.expression = expression
        self.message = message
        self.contract_id = contract_id
        self.context = context or {}
        detail = f"[{contract_id}] {kind.value}: `{expression}` failed: {message}"
        if self.context:
            detail += f" (context: {self.context})"
        super().__init__(detail)


def require(
    predicate: Callable[..., bool],
    message: str = "Precondition failed",
    contract_id: str = "urn:omega:python:contract",
) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Decorator asserting a function precondition."""

    def decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        sig = inspect.signature(fn)

        @functools.wraps(fn)
        def wrapper(*args: Any, **kwargs: Any) -> Any:
            bound = sig.bind(*args, **kwargs)
            bound.apply_defaults()
            # Evaluate predicate with matching arguments
            pred_params = inspect.signature(predicate).parameters
            call_kwargs = {k: v for k, v in bound.arguments.items() if k in pred_params}
            if not predicate(**call_kwargs):
                raise ContractViolationError(
                    kind=ViolationKind.PRECONDITION,
                    expression=inspect.getsource(predicate).strip(),
                    message=message,
                    contract_id=contract_id,
                    context=bound.arguments,
                )
            return fn(*args, **kwargs)

        return wrapper

    return decorator


def ensure(
    predicate: Callable[[Any], bool],
    message: str = "Postcondition failed",
    contract_id: str = "urn:omega:python:contract",
) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Decorator asserting a function postcondition over its return value."""

    def decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        @functools.wraps(fn)
        def wrapper(*args: Any, **kwargs: Any) -> Any:
            result = fn(*args, **kwargs)
            if not predicate(result):
                raise ContractViolationError(
                    kind=ViolationKind.POSTCONDITION,
                    expression=inspect.getsource(predicate).strip(),
                    message=message,
                    contract_id=contract_id,
                    context={"result": result},
                )
            return result

        return wrapper

    return decorator


class StrictContractModel(BaseModel):
    """Base model enforcing non-coercive strict type validation and zero extraneous fields."""

    model_config = ConfigDict(
        strict=True,
        frozen=True,
        extra="forbid",
        validate_default=True,
    )

    @classmethod
    def export_json_schema(cls) -> Dict[str, Any]:
        """Dynamically emit JSON Schema Draft 2020-12 without maintaining static YAML files."""
        return cls.model_json_schema()


# ---------------------------------------------------------------------------
# Python Type-State Protocol
# ---------------------------------------------------------------------------

class UnverifiedState:
    pass

class VerifiedState:
    pass

class AdmittedState:
    pass

S = TypeVar("S", UnverifiedState, VerifiedState, AdmittedState)
T = TypeVar("T")


@dataclass(frozen=True)
class InCodeContractEnvelope(Generic[S, T]):
    """Type-state envelope for payloads progressing through verification gates."""

    contract_id: str
    payload: T

    @classmethod
    def create(cls, contract_id: str, payload: T) -> InCodeContractEnvelope[UnverifiedState, T]:
        return InCodeContractEnvelope[UnverifiedState, T](contract_id=contract_id, payload=payload)

    def verify(
        self: InCodeContractEnvelope[UnverifiedState, T],
        verifier: Callable[[T], bool],
        message: str = "Verification failed",
    ) -> InCodeContractEnvelope[VerifiedState, T]:
        if not verifier(self.payload):
            raise ContractViolationError(
                kind=ViolationKind.TYPE_STATE,
                expression="verifier(payload)",
                message=message,
                contract_id=self.contract_id,
                context={"payload": self.payload},
            )
        return InCodeContractEnvelope[VerifiedState, T](
            contract_id=self.contract_id, payload=self.payload
        )

    def admit(
        self: InCodeContractEnvelope[VerifiedState, T],
    ) -> InCodeContractEnvelope[AdmittedState, T]:
        return InCodeContractEnvelope[AdmittedState, T](
            contract_id=self.contract_id, payload=self.payload
        )

    def unwrap(self: InCodeContractEnvelope[AdmittedState, T]) -> T:
        return self.payload

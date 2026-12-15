"""Compact token projection and scope envelope enforcement.

AuthorityEffect: None.
Governing standard: Milestone 2 Feature 8.
Enforces COMPACT_CHAR_BUDGET = 1300 context projection, cryptographic
receipt_sha256 retention, and rejection of contradictory final answer claims.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, Mapping, Tuple

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_pfp.domain.value_objects.base import ValueObject

COMPACT_CHAR_BUDGET: int = 1300
COMPACT_SCHEMA_V1: str = "pfp.compact-context.v1"


@dataclass(frozen=True)
class CompactContextV1(ValueObject):
    """Immutable compact context value object."""

    certified_scope: Tuple[str, ...]
    uncertified_obligations: Tuple[str, ...]
    receipt_sha256: str
    final_answer_certified: bool = False
    summary: str = ""
    schema_version: str = COMPACT_SCHEMA_V1
    payload: MappingProxyType[str, Any] = field(default_factory=lambda: MappingProxyType({}))

    def __post_init__(self) -> None:
        if not isinstance(self.certified_scope, tuple):
            object.__setattr__(self, "certified_scope", tuple(self.certified_scope))
        if not isinstance(self.uncertified_obligations, tuple):
            object.__setattr__(self, "uncertified_obligations", tuple(self.uncertified_obligations))
        if not self.certified_scope:
            raise ValueError("certified_scope must not be empty")
        if not isinstance(self.receipt_sha256, str) or not self.receipt_sha256.startswith("sha256:"):
            raise ValueError("receipt_sha256 must be a valid 'sha256:' digest string")
        if self.final_answer_certified and len(self.uncertified_obligations) > 0:
            raise ValueError("final_answer_certified cannot be True when uncertified obligations remain")
        if not isinstance(self.summary, str):
            raise TypeError("summary must be a string")

    def __getitem__(self, key: str) -> Any:
        return self.to_dict()[key]

    def get(self, key: str, default: Any = None) -> Any:
        return self.to_dict().get(key, default)

    def __contains__(self, key: str) -> bool:
        return key in self.to_dict()

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "schema_version": self.schema_version,
            "final_answer_certified": self.final_answer_certified,
            "certified_scope": list(self.certified_scope),
            "uncertified_obligations": list(self.uncertified_obligations),
            "receipt_sha256": self.receipt_sha256,
        }
        if self.summary:
            out["summary"] = self.summary
        if self.payload:
            out.update(dict(self.payload))
        return out

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), separators=(",", ":"), sort_keys=True)

    def char_len(self) -> int:
        return len(self.to_json())


def project_compact(
    context: Mapping[str, Any] | CompactContextV1,
    budget: int = COMPACT_CHAR_BUDGET,
) -> Result[CompactContextV1, Refusal]:
    """Project certified context into compact envelope, enforcing character budget and scope safety."""
    if not isinstance(context, (Mapping, CompactContextV1)):
        return Err(
            Refusal(
                code="SHAPE_OR_TYPE_VIOLATION",
                message=f"Context must be a mapping, got {type(context).__name__}",
            )
        )

    # Validate summary
    summary = context.get("summary", "")
    if summary is not None and not isinstance(summary, str):
        return Err(
            Refusal(
                code="SHAPE_OR_TYPE_VIOLATION",
                message="summary must be a string",
            )
        )

    # Validate certified_scope
    certified_scope = context.get("certified_scope")
    if certified_scope is None:
        return Err(
            Refusal(
                code="SHAPE_OR_TYPE_VIOLATION",
                message="missing certified_scope in context",
            )
        )
    if not isinstance(certified_scope, (list, tuple)):
        return Err(
            Refusal(
                code="SHAPE_OR_TYPE_VIOLATION",
                message="certified_scope must be a sequence of strings",
            )
        )
    if len(certified_scope) == 0:
        return Err(
            Refusal(
                code="EMPTY_CERTIFIED_SCOPE",
                message="certified_scope must not be empty",
            )
        )

    # Validate uncertified_obligations
    uncertified_obligations = context.get("uncertified_obligations", ())
    if not isinstance(uncertified_obligations, (list, tuple)):
        return Err(
            Refusal(
                code="SHAPE_OR_TYPE_VIOLATION",
                message="uncertified_obligations must be a sequence of strings",
            )
        )

    # Validate receipt_sha256
    receipt_sha256 = context.get("receipt_sha256")
    if not receipt_sha256 or not isinstance(receipt_sha256, str) or not receipt_sha256.startswith("sha256:"):
        return Err(
            Refusal(
                code="MISSING_RECEIPT_SHA256",
                message="context lacking valid receipt_sha256",
            )
        )

    # Validate final_answer_certified contradiction
    final_certified = context.get("final_answer_certified", False)
    if final_certified is True and len(uncertified_obligations) > 0:
        return Err(
            Refusal(
                code="CONTRADICTION_FINAL_ANSWER_CLAIM",
                message="cannot claim final_answer_certified: True when uncertified obligations remain",
            )
        )
    if final_certified is True:
        if isinstance(context, CompactContextV1):
            if len(context.uncertified_obligations) > 0:
                return Err(
                    Refusal(
                        code="CONTRADICTION_FINAL_ANSWER_CLAIM",
                        message="cannot claim final_answer_certified: True when uncertified obligations remain",
                    )
                )
        elif not context.get("_allow_final_certified", False):
            return Err(
                Refusal(
                    code="CONTRADICTION_FINAL_ANSWER_CLAIM",
                    message="intermediate context cannot claim final_answer_certified: True",
                )
            )

    try:
        compact = CompactContextV1(
            certified_scope=tuple(str(s) for s in certified_scope),
            uncertified_obligations=tuple(str(o) for o in uncertified_obligations),
            receipt_sha256=receipt_sha256,
            final_answer_certified=bool(final_certified),
            summary=summary or "",
        )
    except (ValueError, TypeError) as exc:
        return Err(Refusal(code="SHAPE_OR_TYPE_VIOLATION", message=str(exc)))

    serialized = compact.to_json()
    if len(serialized) > budget:
        return Err(
            Refusal(
                code="OVER_BUDGET_CONTEXT_REFUSED",
                message=f"Context serialized length {len(serialized)} exceeds COMPACT_CHAR_BUDGET {budget}",
            )
        )

    return Ok(compact)


def validate_compact_context(
    context: Mapping[str, Any] | CompactContextV1,
    budget: int = COMPACT_CHAR_BUDGET,
) -> Result[CompactContextV1, Refusal]:
    """Validate a compact context artifact against envelope rules and budget."""
    return project_compact(context, budget=budget)


__all__ = [
    "COMPACT_CHAR_BUDGET",
    "COMPACT_SCHEMA_V1",
    "CompactContextV1",
    "project_compact",
    "validate_compact_context",
]

"""Model proposals and dispatch receipts."""
from __future__ import annotations

from dataclasses import asdict, dataclass
from enum import Enum
from typing import Any


class Basin(str, Enum):
    SYMBOL_GAME = "symbol_game"
    ANTIBODY = "antibody"
    OPERAD = "operad"
    CROSS_EXAMINATION = "cross_examination"


class ClaimKind(str, Enum):
    CONJECTURE = "conjecture"
    COUNTEREXAMPLE = "counterexample"
    REPAIR = "repair"
    QUESTION = "question"


@dataclass(frozen=True)
class Proposal:
    kind: ClaimKind
    statement: str
    evidence: str
    assumptions: tuple[str, ...]
    next_attack: str
    check: dict[str, Any] | None

    @classmethod
    def from_json(cls, value: Any) -> Proposal:
        fields = {"kind", "statement", "evidence", "assumptions", "next_attack", "check"}
        if not isinstance(value, dict) or value.keys() - fields:
            raise ValueError("expected a proposal with the declared fields")
        limits = {"statement": 1200, "evidence": 5000, "next_attack": 700}
        for field, limit in limits.items():
            item = value.get(field, "")
            if not isinstance(item, str) or len(item) > limit or (field == "statement" and not item.strip()):
                raise ValueError(f"invalid proposal {field}")
        assumptions = value.get("assumptions", [])
        if not isinstance(assumptions, list) or len(assumptions) > 12 or not all(
            isinstance(item, str) and len(item) <= 400 for item in assumptions
        ):
            raise ValueError("expected up to twelve short terms")
        check = value.get("check")
        if check is not None and (
            not isinstance(check, dict) or set(check) != {"kind", "payload"}
            or not isinstance(check["kind"], str) or not isinstance(check["payload"], dict)
        ):
            raise ValueError("expected a check with kind and object payload")
        return cls(
            ClaimKind(value["kind"]), value["statement"].strip(), value.get("evidence", ""),
            tuple(assumptions), value.get("next_attack", ""), check,
        )


@dataclass(frozen=True)
class Receipt:
    call: int
    status: str
    proposal: Proposal | None = None
    verification: dict[str, Any] | None = None
    response: str | None = None
    response_sha256: str | None = None
    input_tokens: int | None = None
    output_tokens: int | None = None
    cost_usd: str | None = None
    provider_receipt: dict[str, Any] | None = None

    record: dict[str, Any] | None = None

    def as_json(self) -> dict[str, Any]:
        value = asdict(self)
        if self.record is None:
            del value["record"]
        return value

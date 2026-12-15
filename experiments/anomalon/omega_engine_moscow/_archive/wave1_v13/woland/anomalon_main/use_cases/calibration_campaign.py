"""Campaign-wide spend and token caps across reference calls and Woland runs.

One campaign ledger records every arm's observed tokens, host-rated cost and wall
time. Admission refuses a new arm unless its declared worst case fits inside the
remaining campaign allowance, so caps hold across runs that each have their own
provider ledger. Rated cost is an estimate from a pinned price table, not a bill.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from decimal import Decimal


@dataclass(frozen=True)
class CampaignCaps:
    max_cost_usd: Decimal
    max_tokens: int

    def __post_init__(self) -> None:
        if type(self.max_cost_usd) is not Decimal or not self.max_cost_usd.is_finite() or self.max_cost_usd <= 0:
            raise ValueError("CAMPAIGN_COST_CAP_INVALID")
        if type(self.max_tokens) is not int or self.max_tokens <= 0:
            raise ValueError("CAMPAIGN_TOKEN_CAP_INVALID")


@dataclass(frozen=True)
class ArmRecord:
    """One finished arm: a direct reference call, one Woland run, or one self-digestion pass."""

    label: str
    kind: str
    model: str
    input_tokens: int
    output_tokens: int
    rated_cost_usd: Decimal
    unknown_cost_attempts: int
    wall_seconds: float
    provider_calls: int
    checker_exit: int | None
    answer: object = None
    notes: dict = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.kind not in ("reference", "woland", "digestion"):
            raise ValueError("ARM_KIND_INVALID")
        for name in ("input_tokens", "output_tokens", "unknown_cost_attempts", "provider_calls"):
            value = getattr(self, name)
            if type(value) is not int or value < 0:
                raise ValueError("ARM_COUNT_INVALID: " + name)
        if type(self.rated_cost_usd) is not Decimal or self.rated_cost_usd < 0:
            raise ValueError("ARM_COST_INVALID")

    @property
    def tokens(self) -> int:
        return self.input_tokens + self.output_tokens

    def to_dict(self) -> dict:
        return {"label": self.label, "kind": self.kind, "model": self.model,
            "input_tokens": self.input_tokens, "output_tokens": self.output_tokens,
            "rated_cost_usd": format(self.rated_cost_usd, "f"),
            "unknown_cost_attempts": self.unknown_cost_attempts, "wall_seconds": self.wall_seconds,
            "provider_calls": self.provider_calls, "checker_exit": self.checker_exit,
            "answer": self.answer, "notes": self.notes}

    @classmethod
    def from_dict(cls, data: dict) -> ArmRecord:
        return cls(label=data["label"], kind=data["kind"], model=data["model"],
            input_tokens=data["input_tokens"], output_tokens=data["output_tokens"],
            rated_cost_usd=Decimal(data["rated_cost_usd"]),
            unknown_cost_attempts=data["unknown_cost_attempts"], wall_seconds=data["wall_seconds"],
            provider_calls=data["provider_calls"], checker_exit=data["checker_exit"],
            answer=data.get("answer"), notes=data.get("notes", {}))


@dataclass(frozen=True)
class CampaignTotals:
    cost_usd: Decimal
    tokens: int
    unknown_cost_attempts: int


def totals(records: tuple[ArmRecord, ...]) -> CampaignTotals:
    return CampaignTotals(sum((r.rated_cost_usd for r in records), Decimal(0)),
        sum(r.tokens for r in records), sum(r.unknown_cost_attempts for r in records))


def admit_arm(caps: CampaignCaps, records: tuple[ArmRecord, ...], *,
              worst_case_cost_usd: Decimal, worst_case_tokens: int) -> str | None:
    """Return a refusal code, or None when the declared worst case still fits."""
    spent = totals(records)
    if spent.unknown_cost_attempts:
        return "CAMPAIGN_UNKNOWN_COST_OUTSTANDING"
    if type(worst_case_tokens) is not int or worst_case_tokens <= 0:
        return "CAMPAIGN_WORST_CASE_REQUIRED"
    if type(worst_case_cost_usd) is not Decimal or worst_case_cost_usd <= 0:
        return "CAMPAIGN_WORST_CASE_REQUIRED"
    if spent.cost_usd + worst_case_cost_usd > caps.max_cost_usd:
        return "CAMPAIGN_COST_CAP"
    if spent.tokens + worst_case_tokens > caps.max_tokens:
        return "CAMPAIGN_TOKEN_CAP"
    return None


def answers_match(left: object, right: object, keys: tuple[str, ...]) -> dict:
    """Compare the named fields of two parsed answers exactly; report each difference."""
    if not isinstance(left, dict) or not isinstance(right, dict):
        return {"match": False, "differences": {"_answer": "unparsed"}}
    differences = {key: {"left": left.get(key), "right": right.get(key)}
        for key in keys if key not in left or key not in right or left[key] != right[key]
        or type(left[key]) is not type(right[key])}
    return {"match": not differences, "differences": differences}

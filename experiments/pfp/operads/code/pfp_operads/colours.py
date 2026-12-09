"""Closed canonical colour universe, polarity, terms, and ROP result types.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import json
from typing import Any, Callable, Generic, TypeVar

AUTHORITY_EFFECT_NONE: str = "None"

CANONICAL_COLOURS: tuple[str, ...] = (
    "Audit",
    "Code",
    "Contract",
    "Diagram",
    "Ledger",
    "Paper",
    "Post",
    "Proof",
    "Receipt",
    "State",
)

SETTLED_SUBCOLOURS: tuple[str, ...] = (
    "Audit.hype_hits",
    "Audit.layout_findings",
    "Audit.lint_diff",
    "Audit.sfh_findings",
    "Audit.shadow_violations",
    "Audit.verdict",
    "Code.purged",
    "Ledger.source_hashes",
)


class Colour(str, Enum):
    """Closed 10-colour universe C_10 reconciled from omega_operad_canon."""

    AUDIT = "Audit"
    CODE = "Code"
    CONTRACT = "Contract"
    DIAGRAM = "Diagram"
    LEDGER = "Ledger"
    PAPER = "Paper"
    POST = "Post"
    PROOF = "Proof"
    RECEIPT = "Receipt"
    STATE = "State"

    @classmethod
    def parse(cls, raw: object) -> Result[Colour]:
        """Parse an exact canonical C_10 colour name without silent coercion."""
        if type(raw) is not str:
            return Refusal(
                code=RefusalCode.INVALID_COLOUR,
                message=f"Colour must be a str, got {type(raw).__name__}",
                detail={"raw_type": type(raw).__name__},
            )
        for member in cls:
            if member.value == raw:
                return Ok(member)
        return Refusal(
            code=RefusalCode.INVALID_COLOUR,
            message=f"Colour {raw!r} is outside closed C_10",
            detail={"colour": raw},
        )


class Polarity(str, Enum):
    """Binary polarized operad core: PLUS (O^+ constructive) and MINUS (O^- interrogative)."""

    PLUS = "PLUS"
    MINUS = "MINUS"

    @classmethod
    def parse(cls, raw: object) -> Result[Polarity]:
        if type(raw) is not str:
            return Refusal(
                code=RefusalCode.POLARITY_BLOCKED,
                message=f"Polarity must be a str, got {type(raw).__name__}",
            )
        for member in cls:
            if member.value == raw:
                return Ok(member)
        return Refusal(
            code=RefusalCode.POLARITY_BLOCKED,
            message=f"Unknown polarity {raw!r}",
            detail={"polarity": raw},
        )


class ResidualEffect(str, Enum):
    """Canonical 4-value residual effect classification."""

    UNKNOWN = "unknown"
    CONTRACTIVE = "contractive"
    NEUTRAL = "neutral"
    DILATIVE = "dilative"

    @classmethod
    def parse(cls, raw: object) -> Result[ResidualEffect]:
        if type(raw) is not str:
            return Refusal(
                code=RefusalCode.INVENTORY_DRIFT,
                message=f"ResidualEffect must be a str, got {type(raw).__name__}",
            )
        for member in cls:
            if member.value == raw:
                return Ok(member)
        return Refusal(
            code=RefusalCode.INVENTORY_DRIFT,
            message=f"Unknown residual_effect {raw!r}",
            detail={"residual_effect": raw},
        )


class RefusalCode(str, Enum):
    """Closed set of typed fail-closed refusal codes shared across Python and Rust."""

    INVALID_COLOUR = "INVALID_COLOUR"
    ARITY_MISMATCH = "ARITY_MISMATCH"
    COLOUR_MISMATCH = "COLOUR_MISMATCH"
    SLOT_OUT_OF_RANGE = "SLOT_OUT_OF_RANGE"
    INVALID_IDENTITY = "INVALID_IDENTITY"
    POLARITY_BLOCKED = "POLARITY_BLOCKED"
    NO_ADMISSIBLE_PATH = "NO_ADMISSIBLE_PATH"
    COMPOSITION_LIMIT = "COMPOSITION_LIMIT"
    SLICE_VIOLATION = "SLICE_VIOLATION"
    AUTHORITY_VIOLATION = "AUTHORITY_VIOLATION"
    INVALID_RATIONAL = "INVALID_RATIONAL"
    PROTECTED_GATE = "PROTECTED_GATE"
    INVALID_FALSE_POSITIVE = "INVALID_FALSE_POSITIVE"
    GUARD_SLOT_INVALID = "GUARD_SLOT_INVALID"
    DUPLICATE_OPERATION = "DUPLICATE_OPERATION"
    EXECUTOR_FAILED = "EXECUTOR_FAILED"
    DETECTOR_FAILED = "DETECTOR_FAILED"
    INVENTORY_DRIFT = "INVENTORY_DRIFT"
    RECEIPT_TAMPERED = "RECEIPT_TAMPERED"
    OI2_PORT = "OI2_PORT"
    OI5_REFINES = "OI5_REFINES"
    FACET_DUPLICATE = "FACET_DUPLICATE"
    FACET_MISSING = "FACET_MISSING"
    FACET_UNKNOWN = "FACET_UNKNOWN"
    FACET_INVALID = "FACET_INVALID"


@dataclass(frozen=True)
class Terms:
    """Explicit terms on which an operation or result holds between parties.

    Replaces legacy 'admission' terminology. Carries no external authority.
    """

    holds_on: tuple[str, ...] = ()
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        if type(self.authority_effect) is not str or self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError(
                f"AuthorityEffect must be {AUTHORITY_EFFECT_NONE!r}, got {self.authority_effect!r}"
            )
        cleaned: list[str] = []
        for item in self.holds_on:
            if type(item) is not str or not item.strip():
                raise ValueError("Each term in holds_on must be a non-empty str")
            cleaned.append(item)
        object.__setattr__(self, "holds_on", tuple(cleaned))

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": self.authority_effect,
            "holds_on": list(self.holds_on),
        }

    def union(self, other: Terms) -> Terms:
        """Combine terms deterministically in sorted unique order."""
        merged = tuple(sorted(set(self.holds_on) | set(other.holds_on)))
        return Terms(holds_on=merged, authority_effect=AUTHORITY_EFFECT_NONE)


T = TypeVar("T")
U = TypeVar("U")


@dataclass(frozen=True)
class Ok(Generic[T]):
    """Successful Railway-Oriented Programming result carrier."""

    value: T
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("Ok result must carry AuthorityEffect == 'None'")

    @property
    def is_ok(self) -> bool:
        return True

    @property
    def is_refusal(self) -> bool:
        return False

    def map(self, fn: Callable[[T], U]) -> Result[U]:
        return Ok(fn(self.value))

    def and_then(self, fn: Callable[[T], Result[U]]) -> Result[U]:
        return fn(self.value)


@dataclass(frozen=True)
class Refusal:
    """Typed fail-closed refusal carrier (never a silent default or swallowed exception)."""

    code: RefusalCode
    message: str
    detail: dict[str, Any] | None = None
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        if not isinstance(self.code, RefusalCode):
            raise TypeError("Refusal.code must be a RefusalCode")
        if type(self.message) is not str or not self.message:
            raise ValueError("Refusal.message must be a non-empty str")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("Refusal must carry AuthorityEffect == 'None'")

    @property
    def is_ok(self) -> bool:
        return False

    @property
    def is_refusal(self) -> bool:
        return True

    def map(self, fn: Callable[[Any], Any]) -> Refusal:
        return self

    def and_then(self, fn: Callable[[Any], Result[Any]]) -> Refusal:
        return self

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "authority_effect": self.authority_effect,
            "code": self.code.value,
            "message": self.message,
        }
        if self.detail is not None:
            out["detail"] = self.detail
        return out


Result = Ok[T] | Refusal


def ensure_exact_int(value: object, name: str) -> Result[int]:
    """Validate strict int (rejecting bool and non-int types)."""
    if type(value) is not int:
        return Refusal(
            code=RefusalCode.INVALID_RATIONAL,
            message=f"{name} must be an exact int, got {type(value).__name__}",
        )
    return Ok(value)


def make_exact_fraction(num: object, den: object = 1, *, allow_negative: bool = True) -> Result[Fraction]:
    """Construct an exact Fraction from strict integers, rejecting booleans and zero/negative denominators."""
    if type(num) is not int or type(den) is not int:
        return Refusal(
            code=RefusalCode.INVALID_RATIONAL,
            message=(
                f"Rational numerator/denominator must be exact int, "
                f"got ({type(num).__name__}, {type(den).__name__})"
            ),
        )
    if den <= 0:
        return Refusal(
            code=RefusalCode.INVALID_RATIONAL,
            message=f"Rational denominator must be strictly positive, got {den}",
        )
    if not allow_negative and num < 0:
        return Refusal(
            code=RefusalCode.INVALID_RATIONAL,
            message=f"Rational must be non-negative, got {num}/{den}",
        )
    return Ok(Fraction(num, den))


def require_fraction(value: object, name: str, *, allow_negative: bool = True) -> Result[Fraction]:
    """Validate an already-constructed Fraction (or strict int) without accepting floats or bools."""
    if type(value) is int:
        frac = Fraction(value, 1)
    elif isinstance(value, Fraction):
        frac = value
    else:
        return Refusal(
            code=RefusalCode.INVALID_RATIONAL,
            message=f"{name} must be Fraction or exact int, got {type(value).__name__}",
        )
    if not allow_negative and frac < 0:
        return Refusal(
            code=RefusalCode.INVALID_RATIONAL,
            message=f"{name} must be non-negative, got {format_fraction(frac)}",
        )
    return Ok(frac)


def format_fraction(value: Fraction) -> str:
    """Deterministic canonical 'num/den' representation shared with Rust Ratio."""
    return f"{value.numerator}/{value.denominator}"


def canonical_json(obj: Any) -> str:
    """Deterministic compact sorted-key ASCII JSON profile."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)

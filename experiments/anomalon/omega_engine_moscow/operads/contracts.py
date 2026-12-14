"""Wave 1 Topic 3 (operads) inbound immune and exact threshold contracts.

AuthorityEffect: None.
GenesisEffect: None.

Defines pure-stdlib boundary contracts consumed by ``operads`` without
importing ``eis`` internals (``RQ-OP-02``, ``OPP-11``) and exact integer /
``fractions.Fraction`` gating helpers matching ``OP-DEC-06`` (``OBS-10``,
``RQ-OP-03``).
"""

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
import re
from typing import Final, Protocol, runtime_checkable

_SHA256_HEX_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-f]{64}$")
_U32_MAX: Final[int] = (1 << 32) - 1
DAY_US: Final[int] = 86_400_000_000


def _require_exact_int(value: object, label: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact int (got {type(value).__name__})")
    return value


def _require_non_empty_str(value: object, label: str) -> str:
    if type(value) is not str or not value.strip():
        raise ValueError(f"{label} must be a non-empty str")
    return value


def _require_sha256_hex(value: object, label: str = "candidate_sha256") -> str:
    if type(value) is not str or not _SHA256_HEX_RE.fullmatch(value):
        raise ValueError(f"{label} must be 64 lowercase hexadecimal characters")
    return value


class ImmuneScreenDisposition(str, Enum):
    """Diagnostic-only disposition emitted across ``ImmuneScreenPort``."""

    AllowDiagnostic = "AllowDiagnostic"
    Quarantine = "Quarantine"


@dataclass(frozen=True)
class ImmuneScreenRequestV1:
    """Narrow inbound request passed from ``operads`` to ``ImmuneScreenPort``."""

    candidate_sha256: str
    canonical_bytes: bytes
    lineage_depth: int
    terms_id: str

    def __post_init__(self) -> None:
        _require_sha256_hex(self.candidate_sha256, "candidate_sha256")
        if type(self.canonical_bytes) is not bytes or len(self.canonical_bytes) == 0:
            raise ValueError("canonical_bytes must be non-empty bytes")
        depth = _require_exact_int(self.lineage_depth, "lineage_depth")
        if depth < 0 or depth > _U32_MAX:
            raise ValueError("lineage_depth must fit in u32 (0..=4294967295)")
        _require_non_empty_str(self.terms_id, "terms_id")

    def digest_matches_bytes(self) -> bool:
        """Check whether ``candidate_sha256`` equals SHA-256 of ``canonical_bytes``."""
        return hashlib.sha256(self.canonical_bytes).hexdigest() == self.candidate_sha256


@dataclass(frozen=True)
class ImmuneScreenVerdictV1:
    """Diagnostic verdict returned by an ``ImmuneScreenPort`` implementation."""

    disposition: ImmuneScreenDisposition
    candidate_sha256: str
    terms_id: str
    rule_id: str | None = None
    reason_code: str | None = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if not isinstance(self.disposition, ImmuneScreenDisposition):
            raise ValueError("disposition must be an ImmuneScreenDisposition")
        _require_sha256_hex(self.candidate_sha256, "candidate_sha256")
        _require_non_empty_str(self.terms_id, "terms_id")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must remain 'None'")
        if self.disposition is ImmuneScreenDisposition.Quarantine:
            _require_non_empty_str(self.rule_id, "rule_id")
            _require_non_empty_str(self.reason_code, "reason_code")
        elif self.rule_id is not None or self.reason_code is not None:
            raise ValueError("AllowDiagnostic verdicts must not carry rule_id or reason_code")


@dataclass(frozen=True)
class ImmuneScreenRefusalV1:
    """Fail-closed refusal returned when screening cannot evaluate a request."""

    reason_code: str
    message: str
    terms_id: str = ""
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _require_non_empty_str(self.reason_code, "reason_code")
        _require_non_empty_str(self.message, "message")
        if type(self.terms_id) is not str:
            raise ValueError("terms_id must be a str")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must remain 'None'")


@runtime_checkable
class ImmuneScreenPort(Protocol):
    """Inbound port owned by ``operads``; breaks ``pfp_operads/families/immune.rs`` cycle."""

    def screen_candidate(
        self, req: ImmuneScreenRequestV1
    ) -> ImmuneScreenVerdictV1 | ImmuneScreenRefusalV1:
        """Screen one canonical candidate payload with ``AuthorityEffect: None``."""
        ...


@dataclass(frozen=True)
class ThresholdGateReceiptV1:
    """Exact rational and integer microsecond receipt for ``OP-DEC-06`` (``OBS-10``)."""

    passed: bool
    span_passed: bool
    fraction_passed: bool
    span_us: int
    minimum_span_us: int
    candidates_count: int
    roster_size: int
    candidate_fraction: Fraction
    max_candidate_fraction: Fraction
    reasons: tuple[str, ...]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("authority_effect must remain 'None'")
        if (
            type(self.passed) is not bool
            or type(self.span_passed) is not bool
            or type(self.fraction_passed) is not bool
        ):
            raise ValueError("passed, span_passed, and fraction_passed must be bool")
        span = _require_exact_int(self.span_us, "span_us")
        min_span = _require_exact_int(self.minimum_span_us, "minimum_span_us")
        candidates = _require_exact_int(self.candidates_count, "candidates_count")
        roster = _require_exact_int(self.roster_size, "roster_size")
        if span < 0 or min_span < 0 or candidates < 0 or roster < 0:
            raise ValueError("span and count fields must be >= 0")
        if candidates > roster:
            raise ValueError("candidates_count cannot exceed roster_size")
        if type(self.candidate_fraction) is not Fraction or type(self.max_candidate_fraction) is not Fraction:
            raise ValueError("fraction fields must be exact fractions.Fraction")
        if self.max_candidate_fraction < Fraction(0, 1) or self.max_candidate_fraction > Fraction(1, 1):
            raise ValueError("max_candidate_fraction must lie in [0, 1]")
        expected_fraction = Fraction(0, 1) if roster == 0 else Fraction(candidates, roster)
        if self.candidate_fraction != expected_fraction:
            raise ValueError("candidate_fraction does not match candidates_count / roster_size")
        expected_span_passed = span >= min_span
        if self.span_passed is not expected_span_passed:
            raise ValueError("span_passed does not match span_us >= minimum_span_us")
        expected_fraction_passed = (
            True
            if roster == 0
            else (
                candidates * self.max_candidate_fraction.denominator
                <= self.max_candidate_fraction.numerator * roster
            )
        )
        if self.fraction_passed is not expected_fraction_passed:
            raise ValueError("fraction_passed does not match candidate_fraction <= max_candidate_fraction")
        if self.passed is not (self.span_passed and self.fraction_passed):
            raise ValueError("passed must equal span_passed and fraction_passed")
        if type(self.reasons) is not tuple or any(type(r) is not str or not r.strip() for r in self.reasons):
            raise ValueError("reasons must be a tuple of non-empty strings")
        if self.passed and self.reasons != ():
            raise ValueError("passing receipt must have empty reasons")
        if not self.passed and not self.reasons:
            raise ValueError("failing receipt must carry at least one reason")


@dataclass(frozen=True)
class BigRationalThresholdGateV1:
    """Exact microsecond and ``Fraction`` cross-multiplication gate (zero ``float``)."""

    minimum_ledger_days: int
    max_candidate_fraction: Fraction

    def __post_init__(self) -> None:
        days = _require_exact_int(self.minimum_ledger_days, "minimum_ledger_days")
        if days < 0:
            raise ValueError("minimum_ledger_days must be >= 0")
        if type(self.max_candidate_fraction) is not Fraction:
            raise ValueError(
                "max_candidate_fraction must be an exact fractions.Fraction (float forbidden)"
            )
        if self.max_candidate_fraction < Fraction(0, 1) or self.max_candidate_fraction > Fraction(
            1, 1
        ):
            raise ValueError("max_candidate_fraction must lie in [0, 1]")

    @property
    def minimum_span_us(self) -> int:
        return self.minimum_ledger_days * DAY_US

    def check_span_us(self, first_us: int, last_us: int) -> tuple[bool, int]:
        """Check whether ``last_us - first_us`` meets ``minimum_ledger_days * DAY_US``."""
        first = _require_exact_int(first_us, "first_us")
        last = _require_exact_int(last_us, "last_us")
        if last < first:
            raise ValueError("ledger end precedes its start")
        span_us = last - first
        return (span_us >= self.minimum_span_us, span_us)

    def check_candidate_fraction(
        self, candidates_count: int, roster_size: int
    ) -> tuple[bool, Fraction]:
        """Check ``candidates_count / roster_size <= max_candidate_fraction`` via cross-multiplication."""
        candidates = _require_exact_int(candidates_count, "candidates_count")
        roster = _require_exact_int(roster_size, "roster_size")
        if candidates < 0 or roster < 0:
            raise ValueError("candidates_count and roster_size must be >= 0")
        if candidates > roster:
            raise ValueError("candidates_count cannot exceed roster_size")
        if roster == 0:
            return (True, Fraction(0, 1))
        # Exact cross-multiplication: candidates / roster <= num / den
        lhs = candidates * self.max_candidate_fraction.denominator
        rhs = self.max_candidate_fraction.numerator * roster
        return (lhs <= rhs, Fraction(candidates, roster))

    def evaluate(
        self,
        *,
        first_us: int,
        last_us: int,
        candidates_count: int,
        roster_size: int,
    ) -> ThresholdGateReceiptV1:
        """Evaluate both exact integer microsecond and rational fraction thresholds."""
        span_passed, span_us = self.check_span_us(first_us, last_us)
        fraction_passed, candidate_fraction = self.check_candidate_fraction(
            candidates_count, roster_size
        )
        reasons: list[str] = []
        if not span_passed:
            reasons.append("SPAN_BELOW_MINIMUM_DAYS")
        if not fraction_passed:
            reasons.append("CANDIDATE_FRACTION_EXCEEDS_CEILING")
        return ThresholdGateReceiptV1(
            passed=span_passed and fraction_passed,
            span_passed=span_passed,
            fraction_passed=fraction_passed,
            span_us=span_us,
            minimum_span_us=self.minimum_span_us,
            candidates_count=candidates_count,
            roster_size=roster_size,
            candidate_fraction=candidate_fraction,
            max_candidate_fraction=self.max_candidate_fraction,
            reasons=tuple(reasons),
            authority_effect="None",
        )

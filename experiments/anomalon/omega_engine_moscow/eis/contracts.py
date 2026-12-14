"""Wave 1 EIS contracts: Two-signal non-collapse gate, ImmuneScreenPort adapter, and exact FDP/Hill checks.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Generic, NoReturn, Sequence, TypeVar, Union

T = TypeVar("T")
E = TypeVar("E")

HOST_DANGER_SIGNAL_KINDS: frozenset[str] = frozenset(
    {
        "MALFORMED_PAYLOAD",
        "MANIFEST_CONTAMINATION",
        "PROTECTED_FIELD_VIOLATION",
        "REPLAY_FAILURE",
    }
)

FORBIDDEN_DANGER_OBSERVERS: frozenset[str] = frozenset(
    {
        "model",
        "llm",
        "agent",
        "detector",
        "matcher",
        "derived_from_signal1",
    }
)

MAX_SAFE_PATTERN_CHARS: int = 256
HILL_MIN_COEFFICIENT: int = 1
HILL_MAX_COEFFICIENT: int = 16
DEFAULT_TREG_MAX_FDP: Fraction = Fraction(1, 10)
DEFAULT_TREG_MIN_SAMPLES: int = 10


def _reject_float_or_bool(value: Any, field_name: str) -> None:
    if isinstance(value, bool):
        raise TypeError(f"{field_name} must be an exact integer or Fraction, not bool")
    if isinstance(value, float):
        raise TypeError(f"{field_name} violates ZERO-FLOAT law; use int or fractions.Fraction")


def _require_nonempty_str(value: Any, field_name: str) -> str:
    if type(value) is not str or not value.strip():
        raise ValueError(f"{field_name} must be a non-empty str")
    return value


def _require_exact_int(value: Any, field_name: str, *, minimum: int = 0) -> int:
    _reject_float_or_bool(value, field_name)
    if type(value) is not int:
        raise TypeError(f"{field_name} must be an exact int")
    if value < minimum:
        raise ValueError(f"{field_name} must be >= {minimum}")
    return value


def _require_exact_fraction(value: Any, field_name: str) -> Fraction:
    _reject_float_or_bool(value, field_name)
    if type(value) is int:
        return Fraction(value, 1)
    if type(value) is Fraction:
        return value
    raise TypeError(f"{field_name} must be an exact int or fractions.Fraction")


@dataclass(frozen=True, slots=True)
class Ok(Generic[T]):
    """Successful Railway-Oriented Programming outcome."""

    value: T

    @property
    def is_ok(self) -> bool:
        return True

    @property
    def is_err(self) -> bool:
        return False

    def unwrap(self) -> T:
        return self.value

    def unwrap_err(self) -> NoReturn:
        raise ValueError("cannot unwrap_err from Ok")


@dataclass(frozen=True, slots=True)
class Err(Generic[E]):
    """Fail-closed Railway-Oriented Programming refusal outcome."""

    error: E

    @property
    def is_ok(self) -> bool:
        return False

    @property
    def is_err(self) -> bool:
        return True

    def unwrap(self) -> NoReturn:
        raise ValueError(f"cannot unwrap Err: {self.error}")

    def unwrap_err(self) -> E:
        return self.error


Result = Union[Ok[T], Err[E]]


class ImmuneScreenDisposition(str, Enum):
    """Diagnostic screening dispositions for ImmuneScreenPort."""

    ALLOW_DIAGNOSTIC = "AllowDiagnostic"
    QUARANTINE = "Quarantine"


@dataclass(frozen=True, slots=True)
class Signal1MatchV1:
    """Pattern-matcher hit constituting Signal 1."""

    rule_id: str
    pattern_matched: str
    offset: int

    def __post_init__(self) -> None:
        _require_nonempty_str(self.rule_id, "rule_id")
        _require_nonempty_str(self.pattern_matched, "pattern_matched")
        _require_exact_int(self.offset, "offset", minimum=0)


@dataclass(frozen=True, slots=True)
class DangerSignalV1:
    """Independent host-observed danger record constituting Signal 2."""

    danger_type: str
    observer_id: str
    evidence_digest: str
    defect_count: int = 1
    evidence_spans: tuple[tuple[int, int], ...] = ()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _require_nonempty_str(self.danger_type, "danger_type")
        if type(self.observer_id) is not str:
            raise TypeError("observer_id must be a str")
        _require_nonempty_str(self.evidence_digest, "evidence_digest")
        _require_exact_int(self.defect_count, "defect_count", minimum=0)
        if type(self.evidence_spans) is not tuple:
            raise TypeError("evidence_spans must be a tuple of (start, end) pairs")
        for span in self.evidence_spans:
            if type(span) is not tuple or len(span) != 2:
                raise ValueError("each evidence span must be a 2-tuple (start, end)")
            start = _require_exact_int(span[0], "span_start", minimum=0)
            end = _require_exact_int(span[1], "span_end", minimum=0)
            if start >= end:
                raise ValueError("evidence span must satisfy 0 <= start < end")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")


@dataclass(frozen=True, slots=True)
class DetectorRuleV1:
    """Bounded regex detector rule for Signal 1 screening."""

    rule_id: str
    pattern: str
    active: bool = True
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _require_nonempty_str(self.rule_id, "rule_id")
        _require_nonempty_str(self.pattern, "pattern")
        if len(self.pattern) > MAX_SAFE_PATTERN_CHARS:
            raise ValueError(f"PATTERN_TOO_LONG: exceeds {MAX_SAFE_PATTERN_CHARS} characters")
        if type(self.active) is not bool:
            raise TypeError("active must be a bool")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")
        try:
            re.compile(self.pattern)
        except re.error as exc:
            raise ValueError(f"INVALID_PATTERN: {exc}") from exc

    def find_matches(self, subject: str) -> tuple[Signal1MatchV1, ...]:
        """Return all non-overlapping regex matches if this rule is active."""
        if not self.active:
            return ()
        compiled = re.compile(self.pattern)
        matches: list[Signal1MatchV1] = []
        for hit in compiled.finditer(subject):
            matched_text = hit.group(0)
            if matched_text:
                matches.append(
                    Signal1MatchV1(
                        rule_id=self.rule_id,
                        pattern_matched=matched_text,
                        offset=hit.start(),
                    )
                )
        return tuple(matches)


@dataclass(frozen=True, slots=True)
class ImmuneScreenRequestV1:
    """Structural request implementing the ImmuneScreenPort input contract."""

    candidate_sha256: bytes
    canonical_bytes: bytes
    lineage_depth: int
    terms_id: str
    danger_signal: DangerSignalV1 | None = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.candidate_sha256) is not bytes or len(self.candidate_sha256) != 32:
            raise ValueError("candidate_sha256 must be exact 32-byte bytes")
        if type(self.canonical_bytes) is not bytes:
            raise TypeError("canonical_bytes must be exact bytes")
        if hashlib.sha256(self.canonical_bytes).digest() != self.candidate_sha256:
            raise ValueError("DIGEST_MISMATCH: candidate_sha256 does not match canonical_bytes")
        _require_exact_int(self.lineage_depth, "lineage_depth", minimum=0)
        _require_nonempty_str(self.terms_id, "terms_id")
        if self.danger_signal is not None and type(self.danger_signal) is not DangerSignalV1:
            raise TypeError("danger_signal must be DangerSignalV1 or None")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")


@dataclass(frozen=True, slots=True)
class ImmuneScreenVerdictV1:
    """Diagnostic verdict returned by ImmuneScreenPort implementations."""

    disposition: ImmuneScreenDisposition
    candidate_sha256: bytes
    terms_id: str
    rule_id: str | None = None
    reason_code: str = "NO_SIGNAL"
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.disposition) is not ImmuneScreenDisposition:
            raise TypeError("disposition must be ImmuneScreenDisposition")
        if type(self.candidate_sha256) is not bytes or len(self.candidate_sha256) != 32:
            raise ValueError("candidate_sha256 must be exact 32-byte bytes")
        _require_nonempty_str(self.terms_id, "terms_id")
        _require_nonempty_str(self.reason_code, "reason_code")
        if self.disposition is ImmuneScreenDisposition.QUARANTINE:
            _require_nonempty_str(self.rule_id, "rule_id")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")


@dataclass(frozen=True, slots=True)
class ImmuneScreenRefusalV1:
    """Fail-closed refusal returned when screening invariants fail."""

    code: str
    detail: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _require_nonempty_str(self.code, "code")
        _require_nonempty_str(self.detail, "detail")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")


def compute_signal1_digest(matches: Sequence[Signal1MatchV1]) -> str:
    """Compute canonical SHA-256 digest of a Signal 1 match sequence."""
    rows = sorted([m.rule_id, m.pattern_matched, m.offset] for m in matches)
    encoded = json.dumps(
        rows,
        ensure_ascii=True,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("ascii")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def _spans_overlap(matches: Sequence[Signal1MatchV1], spans: tuple[tuple[int, int], ...]) -> bool:
    for match in matches:
        start = match.offset
        stop = start + max(len(match.pattern_matched), 1)
        for low, high in spans:
            if start < high and low < stop:
                return True
    return False


def check_signals_independent(
    matches: Sequence[Signal1MatchV1],
    danger: DangerSignalV1,
    *,
    detector_id: str,
    detector_predicates: frozenset[str] = frozenset(),
) -> Result[str, ImmuneScreenRefusalV1]:
    """Verify Signal 2 danger evidence is independent of Signal 1 matches."""
    if not danger.observer_id.strip():
        return Err(
            ImmuneScreenRefusalV1(
                code="UNWITNESSED_DANGER_SIGNAL",
                detail="Signal 2 observer_id is empty",
            )
        )
    if danger.danger_type not in HOST_DANGER_SIGNAL_KINDS:
        return Err(
            ImmuneScreenRefusalV1(
                code="UNREGISTERED_DANGER_KIND",
                detail=f"danger_type {danger.danger_type!r} is outside HOST_DANGER_SIGNAL_KINDS",
            )
        )

    observer_cf = danger.observer_id.strip().casefold()
    rule_ids_cf = {m.rule_id.strip().casefold() for m in matches}
    if (
        observer_cf in FORBIDDEN_DANGER_OBSERVERS
        or observer_cf == detector_id.strip().casefold()
        or observer_cf in rule_ids_cf
    ):
        return Err(
            ImmuneScreenRefusalV1(
                code="TWO_SIGNAL_COLLAPSE",
                detail=f"forbidden or Signal-1-coupled observer_id {danger.observer_id!r}",
            )
        )
    if danger.danger_type in detector_predicates:
        return Err(
            ImmuneScreenRefusalV1(
                code="TWO_SIGNAL_COLLAPSE",
                detail=f"danger_type {danger.danger_type!r} overlaps detector_predicates",
            )
        )
    if danger.evidence_digest == compute_signal1_digest(matches):
        return Err(
            ImmuneScreenRefusalV1(
                code="TWO_SIGNAL_COLLAPSE",
                detail="Signal 2 evidence_digest matches Signal 1 match digest",
            )
        )
    if danger.evidence_spans and _spans_overlap(matches, danger.evidence_spans):
        return Err(
            ImmuneScreenRefusalV1(
                code="TWO_SIGNAL_COLLAPSE",
                detail="Signal 2 evidence_spans overlap Signal 1 match span",
            )
        )
    return Ok(f"host:{danger.observer_id}:{danger.danger_type}")


def _extract_digest_bytes(raw_digest: Any) -> bytes | None:
    if type(raw_digest) is bytes and len(raw_digest) == 32:
        return raw_digest
    if type(raw_digest) is str and len(raw_digest) == 64:
        try:
            return bytes.fromhex(raw_digest)
        except ValueError:
            return None
    return None


@dataclass(frozen=True, slots=True)
class TwoSignalDangerGateV1:
    """Stateless Matzinger two-signal gate structurally matching ImmuneScreenPort."""

    rules: tuple[DetectorRuleV1, ...] = ()
    detector_id: str = "eis.two_signal_danger_gate.v1"
    detector_predicates: frozenset[str] = frozenset()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.rules) is not tuple or any(type(r) is not DetectorRuleV1 for r in self.rules):
            raise TypeError("rules must be a tuple of DetectorRuleV1")
        _require_nonempty_str(self.detector_id, "detector_id")
        if type(self.detector_predicates) is not frozenset:
            raise TypeError("detector_predicates must be a frozenset[str]")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")

    def _evaluate_conjunction(
        self,
        *,
        matches: Sequence[Signal1MatchV1],
        danger: DangerSignalV1 | None,
        candidate_sha256: bytes,
        terms_id: str,
    ) -> Result[ImmuneScreenVerdictV1, ImmuneScreenRefusalV1]:
        has_signal1 = len(matches) > 0
        has_signal2 = danger is not None and danger.defect_count > 0

        if not has_signal1 and not has_signal2:
            return Ok(
                ImmuneScreenVerdictV1(
                    disposition=ImmuneScreenDisposition.ALLOW_DIAGNOSTIC,
                    candidate_sha256=candidate_sha256,
                    terms_id=terms_id,
                    rule_id=None,
                    reason_code="NO_SIGNAL",
                )
            )
        if has_signal1 and not has_signal2:
            return Err(
                ImmuneScreenRefusalV1(
                    code="TWO_SIGNAL_COLLAPSE",
                    detail="Signal 1 matched without corroborating Signal 2 danger signal",
                )
            )
        if not has_signal1 and has_signal2:
            return Err(
                ImmuneScreenRefusalV1(
                    code="TWO_SIGNAL_COLLAPSE",
                    detail=(
                        "Signal 2 danger signal without Signal 1 match; "
                        "legacy Signal-2-alone lockdown is closed"
                    ),
                )
            )

        assert danger is not None
        independence = check_signals_independent(
            matches,
            danger,
            detector_id=self.detector_id,
            detector_predicates=self.detector_predicates,
        )
        if independence.is_err:
            return Err(independence.unwrap_err())

        return Ok(
            ImmuneScreenVerdictV1(
                disposition=ImmuneScreenDisposition.QUARANTINE,
                candidate_sha256=candidate_sha256,
                terms_id=terms_id,
                rule_id=matches[0].rule_id,
                reason_code="CORROBORATED_TWO_SIGNAL_DANGER",
            )
        )

    def screen_candidate(
        self,
        req: ImmuneScreenRequestV1,
    ) -> Result[ImmuneScreenVerdictV1, ImmuneScreenRefusalV1]:
        """Screen a candidate structurally matching ImmuneScreenPort.screen_candidate(req)."""
        authority_effect = getattr(req, "authority_effect", "None")
        if authority_effect != "None":
            return Err(
                ImmuneScreenRefusalV1(
                    code="AUTHORITY_EFFECT_NON_NONE",
                    detail="ImmuneScreenPort requests require authority_effect == 'None'",
                )
            )

        canonical_bytes = getattr(req, "canonical_bytes", None)
        if type(canonical_bytes) is not bytes:
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail="canonical_bytes must be exact bytes",
                )
            )

        digest = _extract_digest_bytes(getattr(req, "candidate_sha256", None))
        if digest is None:
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail="candidate_sha256 must be 32 bytes or 64-char hex",
                )
            )
        if hashlib.sha256(canonical_bytes).digest() != digest:
            return Err(
                ImmuneScreenRefusalV1(
                    code="DIGEST_MISMATCH",
                    detail="candidate_sha256 does not match sha256(canonical_bytes)",
                )
            )

        lineage_depth = getattr(req, "lineage_depth", None)
        if type(lineage_depth) is not int or lineage_depth < 0:
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail="lineage_depth must be a non-negative exact int",
                )
            )

        terms_id = getattr(req, "terms_id", None)
        if type(terms_id) is not str or not terms_id.strip():
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail="terms_id must be a non-empty str",
                )
            )

        try:
            subject_text = canonical_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail=f"canonical_bytes must be valid UTF-8: {exc}",
                )
            )

        danger = getattr(req, "danger_signal", None)
        if danger is not None and type(danger) is not DangerSignalV1:
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail="danger_signal must be DangerSignalV1 or None",
                )
            )

        matches: list[Signal1MatchV1] = []
        for rule in self.rules:
            matches.extend(rule.find_matches(subject_text))

        return self._evaluate_conjunction(
            matches=tuple(matches),
            danger=danger,
            candidate_sha256=digest,
            terms_id=terms_id,
        )

    def evaluate_signals(
        self,
        *,
        matches: Sequence[Signal1MatchV1],
        danger: DangerSignalV1 | None,
        candidate_sha256: bytes = b"\x00" * 32,
        terms_id: str = "local-signal-eval",
    ) -> Result[ImmuneScreenVerdictV1, ImmuneScreenRefusalV1]:
        """Direct two-signal conjunction check sharing the core gate logic."""
        if type(candidate_sha256) is not bytes or len(candidate_sha256) != 32:
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail="candidate_sha256 must be exact 32-byte bytes",
                )
            )
        if type(terms_id) is not str or not terms_id.strip():
            return Err(
                ImmuneScreenRefusalV1(
                    code="INVALID_REQUEST",
                    detail="terms_id must be a non-empty str",
                )
            )
        return self._evaluate_conjunction(
            matches=tuple(matches),
            danger=danger,
            candidate_sha256=candidate_sha256,
            terms_id=terms_id,
        )


@dataclass(frozen=True, slots=True)
class HillConsensusCheckV1:
    """Exact-rational Hill allosteric consensus check (coefficient in 1..=16, zero float)."""

    coefficient: int
    half_maximal_constant: Fraction
    threshold: Fraction
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        coeff = _require_exact_int(self.coefficient, "coefficient", minimum=0)
        if coeff < HILL_MIN_COEFFICIENT or coeff > HILL_MAX_COEFFICIENT:
            raise ValueError(
                f"HILL_COEFFICIENT_OUT_OF_RANGE: coefficient must be in [{HILL_MIN_COEFFICIENT}, {HILL_MAX_COEFFICIENT}]"
            )
        constant = _require_exact_fraction(self.half_maximal_constant, "half_maximal_constant")
        if constant <= 0:
            raise ValueError("HALF_MAXIMAL_CONSTANT_OUT_OF_RANGE: constant must be > 0")
        object.__setattr__(self, "half_maximal_constant", constant)
        thresh = _require_exact_fraction(self.threshold, "threshold")
        if thresh <= 0 or thresh >= 1:
            raise ValueError("THRESHOLD_OUT_OF_RANGE: threshold must satisfy 0 < t < 1")
        object.__setattr__(self, "threshold", thresh)
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")

    def response(self, signal: int | Fraction) -> Fraction:
        """Compute exact rational Hill response S^n / (K^n + S^n)."""
        sig = _require_exact_fraction(signal, "signal")
        if sig < 0:
            raise ValueError("SIGNAL_OUT_OF_RANGE: signal must be >= 0")
        s_pow = sig ** self.coefficient
        k_pow = self.half_maximal_constant ** self.coefficient
        return s_pow / (k_pow + s_pow)

    def reaches_threshold(self, signal: int | Fraction) -> bool:
        """Return True iff signal > 0 and exact Hill response >= threshold."""
        sig = _require_exact_fraction(signal, "signal")
        if sig <= 0:
            return False
        return self.response(sig) >= self.threshold


@dataclass(frozen=True, slots=True)
class TregFdpEvaluationV1:
    """Non-mutating exact-rational Treg FDP evaluation receipt (AuthorityEffect: None)."""

    tp: int
    fp: int
    total_samples: int
    min_samples: int
    fdp: Fraction | None
    max_fdp: Fraction
    within_fdp_bound: bool
    propose_anergy: bool
    status: str
    metric_label: str = "FDP_FP_OVER_TP_PLUS_FP"
    true_negatives: int | None = None
    fpr: Fraction | None = None
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class TregFdpCheckV1:
    """Exact-rational Treg False-Discovery Proportion helper (FDP <= 1/10, min_samples=10).

    Measures false-discovery proportion FP / (FP + TP), distinct from population
    false-positive rate FP / (FP + TN) unless optional true_negatives is supplied.
    """

    max_fdp: Fraction = DEFAULT_TREG_MAX_FDP
    min_samples: int = DEFAULT_TREG_MIN_SAMPLES
    policy_id: str = "omega.eis.false-discovery-proportion.v1"
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        max_fdp = _require_exact_fraction(self.max_fdp, "max_fdp")
        if max_fdp < 0 or max_fdp > 1:
            raise ValueError("INVALID_FALSE_DISCOVERY_THRESHOLD: max_fdp must be in [0, 1]")
        object.__setattr__(self, "max_fdp", max_fdp)
        _require_exact_int(self.min_samples, "min_samples", minimum=1)
        _require_nonempty_str(self.policy_id, "policy_id")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")

    def evaluate(
        self,
        *,
        tp: int,
        fp: int,
        true_negatives: int | None = None,
    ) -> TregFdpEvaluationV1:
        """Evaluate exact FDP = Fraction(fp, fp + tp) <= max_fdp without float."""
        tp_val = _require_exact_int(tp, "tp", minimum=0)
        fp_val = _require_exact_int(fp, "fp", minimum=0)
        tn_val: int | None = None
        if true_negatives is not None:
            tn_val = _require_exact_int(true_negatives, "true_negatives", minimum=0)

        total = fp_val + tp_val
        fdp = Fraction(fp_val, total) if total > 0 else None
        fpr = (
            Fraction(fp_val, fp_val + tn_val)
            if (tn_val is not None and (fp_val + tn_val) > 0)
            else None
        )

        if total < self.min_samples:
            return TregFdpEvaluationV1(
                tp=tp_val,
                fp=fp_val,
                total_samples=total,
                min_samples=self.min_samples,
                fdp=fdp,
                max_fdp=self.max_fdp,
                within_fdp_bound=True,
                propose_anergy=False,
                status="INSUFFICIENT_SAMPLES",
                true_negatives=tn_val,
                fpr=fpr,
            )

        assert fdp is not None
        within = fdp <= self.max_fdp
        return TregFdpEvaluationV1(
            tp=tp_val,
            fp=fp_val,
            total_samples=total,
            min_samples=self.min_samples,
            fdp=fdp,
            max_fdp=self.max_fdp,
            within_fdp_bound=within,
            propose_anergy=not within,
            status="WITHIN_FDP_BOUND" if within else "EXCEEDS_FDP_BOUND",
            true_negatives=tn_val,
            fpr=fpr,
        )

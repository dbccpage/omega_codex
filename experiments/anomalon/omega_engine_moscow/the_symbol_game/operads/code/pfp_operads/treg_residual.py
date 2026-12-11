"""Exact rational residual contractivity tracker and Treg autoimmune supervisor.

Zero floats: all ratios and thresholds use fractions.Fraction and int exclusively.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
from typing import Any

from .colours import (
    AUTHORITY_EFFECT_NONE,
    Ok,
    Refusal,
    RefusalCode,
    ResidualEffect,
    Result,
    canonical_json,
    format_fraction,
    require_fraction,
)

_HEX_LOWER: frozenset[str] = frozenset("0123456789abcdef")


def _is_valid_sha256_hex(value: object) -> bool:
    return type(value) is str and len(value) == 64 and all(ch in _HEX_LOWER for ch in value)


class ContractivityStatus(str, Enum):
    """Exact 3-run audit window residual contractivity classification."""

    CONTRACTIVE_OBSERVED = "CONTRACTIVE_OBSERVED"
    PROVISIONAL = "PROVISIONAL"
    NON_CONTRACTIVE = "NON_CONTRACTIVE"


class AuthorityLevel(str, Enum):
    """Canonical Treg gate authority levels."""

    BLOCKING_GATE = "BLOCKING_GATE"
    DIAGNOSTIC_ONLY = "DIAGNOSTIC_ONLY"


@dataclass(frozen=True)
class ResidualObservation:
    """Single exact rational residual transition (Phi_before -> Phi_after)."""

    op_id: str
    phi_before: Fraction
    phi_after: Fraction

    @property
    def delta_phi(self) -> Fraction:
        return self.phi_after - self.phi_before

    @property
    def step_effect(self) -> ResidualEffect:
        delta = self.delta_phi
        if delta < 0:
            return ResidualEffect.CONTRACTIVE
        if delta == 0:
            return ResidualEffect.NEUTRAL
        return ResidualEffect.DILATIVE


class ResidualTracker:
    """Tracks exact rational DeltaPhi = Phi_after - Phi_before over a 3-run audit window."""

    def __init__(self, window_size: int = 3) -> None:
        if type(window_size) is not int or window_size < 1:
            raise ValueError("window_size must be a positive int")
        self.window_size = window_size
        self._history: dict[str, list[ResidualObservation]] = {}

    def record(
        self,
        op_id: str,
        phi_before: object,
        phi_after: object,
    ) -> Result[ContractivityStatus]:
        """Record one exact rational residual observation and return current classification."""
        if type(op_id) is not str or not op_id.strip():
            return Refusal(
                code=RefusalCode.INVALID_RATIONAL,
                message="op_id must be a non-empty str",
            )
        before_res = require_fraction(phi_before, "phi_before", allow_negative=False)
        if before_res.is_refusal:
            return before_res
        after_res = require_fraction(phi_after, "phi_after", allow_negative=False)
        if after_res.is_refusal:
            return after_res

        obs = ResidualObservation(
            op_id=op_id,
            phi_before=before_res.value,
            phi_after=after_res.value,
        )
        runs = self._history.setdefault(op_id, [])
        runs.append(obs)
        return Ok(self.classify(op_id))

    def window(self, op_id: str) -> tuple[ResidualObservation, ...]:
        runs = self._history.get(op_id, [])
        return tuple(runs[-self.window_size :])

    def classify(self, op_id: str) -> ContractivityStatus:
        """Classify op contractivity from its most recent `window_size` exact rational runs.

        - Any run in the window with DeltaPhi > 0 -> NON_CONTRACTIVE.
        - Fewer than `window_size` runs (all with DeltaPhi <= 0) -> PROVISIONAL.
        - Full `window_size` runs all with DeltaPhi <= 0 -> CONTRACTIVE_OBSERVED.
        """
        win = self.window(op_id)
        if not win:
            return ContractivityStatus.PROVISIONAL
        if any(obs.delta_phi > 0 for obs in win):
            return ContractivityStatus.NON_CONTRACTIVE
        if len(win) < self.window_size:
            return ContractivityStatus.PROVISIONAL
        return ContractivityStatus.CONTRACTIVE_OBSERVED


@dataclass(frozen=True)
class CheckedFalsePositive:
    """Independently checked false-positive witness for a learned anti-op detector."""

    target_operation: str
    subject_sha256: str
    checker_id: str
    evidence_sha256: str

    def __post_init__(self) -> None:
        res = validate_checked_false_positive(self)
        if res.is_refusal:
            raise ValueError(res.message)

    @classmethod
    def create(
        cls,
        target_operation: str,
        subject_sha256: str,
        checker_id: str,
        evidence_sha256: str,
    ) -> Result[CheckedFalsePositive]:
        if type(target_operation) is not str or not target_operation.strip():
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message="target_operation must be a non-empty str",
            )
        if type(checker_id) is not str or not checker_id.strip():
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message="checker_id must be a non-empty str",
            )
        if checker_id == target_operation:
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message="INDEPENDENT_CHECKER_REQUIRED: checker_id cannot equal target_operation",
            )
        if not _is_valid_sha256_hex(subject_sha256):
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message="CHECKED_EVIDENCE_REQUIRED: subject_sha256 must be 64 lowercase hex chars",
            )
        if not _is_valid_sha256_hex(evidence_sha256):
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message="CHECKED_EVIDENCE_REQUIRED: evidence_sha256 must be 64 lowercase hex chars",
            )
        return Ok(
            cls(
                target_operation=target_operation,
                subject_sha256=subject_sha256,
                checker_id=checker_id,
                evidence_sha256=evidence_sha256,
            )
        )


def validate_checked_false_positive(fp: object) -> Result[CheckedFalsePositive]:
    """Validate an existing CheckedFalsePositive instance at supervisor intake."""
    if not isinstance(fp, CheckedFalsePositive):
        return Refusal(
            code=RefusalCode.INVALID_FALSE_POSITIVE,
            message="false_positive must be a CheckedFalsePositive instance",
        )
    if type(fp.target_operation) is not str or not fp.target_operation.strip():
        return Refusal(
            code=RefusalCode.INVALID_FALSE_POSITIVE,
            message="target_operation must be a non-empty str",
        )
    if type(fp.checker_id) is not str or not fp.checker_id.strip():
        return Refusal(
            code=RefusalCode.INVALID_FALSE_POSITIVE,
            message="checker_id must be a non-empty str",
        )
    if fp.checker_id == fp.target_operation:
        return Refusal(
            code=RefusalCode.INVALID_FALSE_POSITIVE,
            message="INDEPENDENT_CHECKER_REQUIRED: checker_id cannot equal target_operation",
        )
    if not _is_valid_sha256_hex(fp.subject_sha256):
        return Refusal(
            code=RefusalCode.INVALID_FALSE_POSITIVE,
            message="CHECKED_EVIDENCE_REQUIRED: subject_sha256 must be 64 lowercase hex chars",
        )
    if not _is_valid_sha256_hex(fp.evidence_sha256):
        return Refusal(
            code=RefusalCode.INVALID_FALSE_POSITIVE,
            message="CHECKED_EVIDENCE_REQUIRED: evidence_sha256 must be 64 lowercase hex chars",
        )
    return Ok(fp)


@dataclass(frozen=True)
class TregReceipt:
    """Deterministic receipt emitted when Treg downgrades an autoimmune anti-op."""

    treg_id: str
    target_operation: str
    downgraded_authority: AuthorityLevel
    toxicity_index: Fraction
    tau_threshold: Fraction
    sample_count: int
    false_positive_count: int
    reason: str
    receipt_hash: str
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("TregReceipt.authority_effect must be 'None'")

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": self.authority_effect,
            "downgraded_authority": self.downgraded_authority.value,
            "false_positive_count": self.false_positive_count,
            "reason": self.reason,
            "receipt_hash": self.receipt_hash,
            "sample_count": self.sample_count,
            "target_operation": self.target_operation,
            "tau_threshold": format_fraction(self.tau_threshold),
            "toxicity_index": format_fraction(self.toxicity_index),
            "treg_id": self.treg_id,
        }


@dataclass(frozen=True)
class TregDecision:
    """Verdict returned by TregSupervisor.record_step."""

    operation_name: str
    authority_level: AuthorityLevel
    sample_count: int
    false_positive_count: int
    toxicity: Fraction
    downgraded_now: bool
    receipt: TregReceipt | None = None
    authority_effect: str = AUTHORITY_EFFECT_NONE


class TregSupervisor:
    """Exact rational autoimmune supervisor (tau = 2/5 = 40%, sample floor N >= 3)."""

    def __init__(
        self,
        tau_threshold: Fraction = Fraction(2, 5),
        min_suppressions: int = 3,
    ) -> None:
        tau_res = require_fraction(tau_threshold, "tau_threshold", allow_negative=False)
        if tau_res.is_refusal or tau_res.value > 1:
            raise ValueError("tau_threshold must be an exact Fraction in [0, 1]")
        if type(min_suppressions) is not int or min_suppressions < 1:
            raise ValueError("min_suppressions must be a positive int")
        self.tau_threshold: Fraction = tau_res.value
        self.min_suppressions: int = min_suppressions
        self._suppressed_counts: dict[str, int] = {}
        self._false_positive_counts: dict[str, int] = {}
        self._seen_subjects: set[tuple[str, str]] = set()
        self._learned_status: dict[str, bool] = {}
        self._downgraded_ops: set[str] = set()
        self._receipts: dict[str, TregReceipt] = {}

    def authority_level(self, operation_name: str) -> AuthorityLevel:
        if operation_name in self._downgraded_ops:
            return AuthorityLevel.DIAGNOSTIC_ONLY
        return AuthorityLevel.BLOCKING_GATE

    def is_downgraded(self, operation_name: str) -> bool:
        return operation_name in self._downgraded_ops

    def receipt_for(self, operation_name: str) -> TregReceipt | None:
        return self._receipts.get(operation_name)

    def record_step(
        self,
        operation_name: str,
        suppressed: bool,
        danger_confirmed: bool,
        *,
        false_positive: CheckedFalsePositive | None = None,
        learned_detector: bool = False,
        protected: bool = False,
    ) -> Result[TregDecision]:
        """Record one anti-op suppression event and evaluate exact rational Treg threshold."""
        if type(operation_name) is not str or not operation_name.strip():
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message="operation_name must be a non-empty str",
            )
        if (
            type(suppressed) is not bool
            or type(danger_confirmed) is not bool
            or type(learned_detector) is not bool
            or type(protected) is not bool
        ):
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message="Boolean flags must be exact bool values",
            )

        if protected:
            if false_positive is not None:
                return Refusal(
                    code=RefusalCode.PROTECTED_GATE,
                    message="PROTECTED_GATE: mandatory controls cannot be regulated by Treg",
                )
            return Ok(self._current_decision(operation_name, downgraded_now=False, receipt=None))

        if false_positive is not None:
            fp_check = validate_checked_false_positive(false_positive)
            if fp_check.is_refusal:
                return fp_check
            if not learned_detector:
                return Refusal(
                    code=RefusalCode.INVALID_FALSE_POSITIVE,
                    message="LEARNED_CHECKED_DETECTOR_REQUIRED",
                )
            if false_positive.target_operation != operation_name:
                return Refusal(
                    code=RefusalCode.INVALID_FALSE_POSITIVE,
                    message="FALSE_POSITIVE_TARGET_MISMATCH",
                )
            if not suppressed or danger_confirmed:
                return Refusal(
                    code=RefusalCode.INVALID_FALSE_POSITIVE,
                    message="CONTRADICTORY_FALSE_POSITIVE",
                )

        prev_learned = self._learned_status.get(operation_name)
        if prev_learned is not None and prev_learned != learned_detector:
            return Refusal(
                code=RefusalCode.INVALID_FALSE_POSITIVE,
                message=(
                    f"INCONSISTENT_DETECTOR_STATUS: learned_detector={learned_detector} "
                    f"conflicts with prior status {prev_learned} for {operation_name!r}"
                ),
            )
        self._learned_status[operation_name] = learned_detector

        if false_positive is not None:
            dedup_key = (operation_name, false_positive.subject_sha256)
            if dedup_key in self._seen_subjects:
                return Ok(
                    self._current_decision(operation_name, downgraded_now=False, receipt=None)
                )
            self._seen_subjects.add(dedup_key)

        if not suppressed or (not danger_confirmed and false_positive is None):
            return Ok(self._current_decision(operation_name, downgraded_now=False, receipt=None))

        total = self._suppressed_counts.get(operation_name, 0) + 1
        fp_count = self._false_positive_counts.get(operation_name, 0) + (
            1 if false_positive is not None else 0
        )
        self._suppressed_counts[operation_name] = total
        self._false_positive_counts[operation_name] = fp_count

        toxicity = Fraction(fp_count, total)
        if (
            learned_detector
            and total >= self.min_suppressions
            and toxicity > self.tau_threshold
            and operation_name not in self._downgraded_ops
        ):
            self._downgraded_ops.add(operation_name)
            tox_str = format_fraction(toxicity)
            tau_str = format_fraction(self.tau_threshold)
            treg_id = (
                "TREG-OP-"
                + hashlib.sha256(f"{operation_name}:{tox_str}".encode("utf-8")).hexdigest()[:12]
            )
            reason = (
                f"Operad anti-op {operation_name} toxicity {tox_str} strictly exceeds "
                f"threshold {tau_str} with sample_count={total} >= {self.min_suppressions}. "
                f"Downgraded from BLOCKING_GATE to DIAGNOSTIC_ONLY."
            )
            payload = {
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "downgraded_authority": AuthorityLevel.DIAGNOSTIC_ONLY.value,
                "false_positive_count": fp_count,
                "reason": reason,
                "sample_count": total,
                "target_operation": operation_name,
                "tau_threshold": tau_str,
                "toxicity_index": tox_str,
                "treg_id": treg_id,
            }
            receipt_hash = hashlib.sha256(canonical_json(payload).encode("utf-8")).hexdigest()
            receipt = TregReceipt(
                treg_id=treg_id,
                target_operation=operation_name,
                downgraded_authority=AuthorityLevel.DIAGNOSTIC_ONLY,
                toxicity_index=toxicity,
                tau_threshold=self.tau_threshold,
                sample_count=total,
                false_positive_count=fp_count,
                reason=reason,
                receipt_hash=receipt_hash,
                authority_effect=AUTHORITY_EFFECT_NONE,
            )
            self._receipts[operation_name] = receipt
            return Ok(
                self._current_decision(operation_name, downgraded_now=True, receipt=receipt)
            )

        return Ok(self._current_decision(operation_name, downgraded_now=False, receipt=None))

    def _current_decision(
        self,
        operation_name: str,
        *,
        downgraded_now: bool,
        receipt: TregReceipt | None,
    ) -> TregDecision:
        total = self._suppressed_counts.get(operation_name, 0)
        fp_count = self._false_positive_counts.get(operation_name, 0)
        toxicity = Fraction(fp_count, total) if total > 0 else Fraction(0, 1)
        return TregDecision(
            operation_name=operation_name,
            authority_level=self.authority_level(operation_name),
            sample_count=total,
            false_positive_count=fp_count,
            toxicity=toxicity,
            downgraded_now=downgraded_now,
            receipt=receipt,
            authority_effect=AUTHORITY_EFFECT_NONE,
        )

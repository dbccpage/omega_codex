"""Retained registrations, reaccess receipts, and SHA-256 deterministic witnesses.

AuthorityEffect: None; not PROVED; finite distinction and receipt witnesses.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from typing import Any

from .core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_int


def payload_digest(payload: object) -> str:
    """Compute a deterministic SHA-256 digest of a serializable object."""
    try:
        data = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    except (TypeError, ValueError):
        data = repr(payload).encode("utf-8")
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True)
class Registration:
    """Registered mark in a designated carrier."""
    carrier_id: str
    mark: Any
    occurrence: int
    retained: bool = True

    def __post_init__(self) -> None:
        object.__setattr__(self, "carrier_id", str(self.carrier_id))
        object.__setattr__(self, "occurrence", require_int(self.occurrence, "occurrence"))
        if not isinstance(self.retained, bool):
            raise TypeError(f"retained flag must be boolean: {self.retained!r}")


@dataclass(frozen=True)
class ReaccessReceipt:
    """Reaccess evaluation matching expected against observed digest."""
    evaluator_id: str
    expected_digest: str
    observed_digest: str
    matches: bool

    def __post_init__(self) -> None:
        object.__setattr__(self, "evaluator_id", str(self.evaluator_id))
        object.__setattr__(self, "expected_digest", str(self.expected_digest))
        object.__setattr__(self, "observed_digest", str(self.observed_digest))
        if not isinstance(self.matches, bool):
            raise TypeError(f"matches flag must be boolean: {self.matches!r}")


@dataclass(frozen=True)
class WitnessReceipt:
    """Certified witness receipt combining registration, reaccess, and tamper-evident digest."""
    registration: Registration
    reaccess: ReaccessReceipt
    receipt_digest: str
    authority_effect: AuthorityEffect = AuthorityEffect.NONE


def make_witness(
    registration: Registration,
    observed_mark: object,
    evaluator_id: str = "evaluator",
) -> Outcome[WitnessReceipt]:
    """Create a witness receipt for an observed mark against a registration."""
    if not registration.retained:
        return Refused(
            RefusalCode.NOT_RETAINED,
            f"Registration for carrier '{registration.carrier_id}' is not retained",
        )

    exp_digest = payload_digest(registration.mark)
    obs_digest = payload_digest(observed_mark)
    matches = (exp_digest == obs_digest)

    reaccess = ReaccessReceipt(
        evaluator_id=evaluator_id,
        expected_digest=exp_digest,
        observed_digest=obs_digest,
        matches=matches,
    )

    if not matches:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Observed digest {obs_digest} does not match expected {exp_digest}",
        )

    receipt_body = {
        "carrier_id": registration.carrier_id,
        "occurrence": registration.occurrence,
        "evaluator_id": evaluator_id,
        "expected_digest": exp_digest,
        "observed_digest": obs_digest,
        "matches": matches,
    }
    r_digest = payload_digest(receipt_body)

    receipt = WitnessReceipt(
        registration=registration,
        reaccess=reaccess,
        receipt_digest=r_digest,
        authority_effect=AuthorityEffect.NONE,
    )
    return Accepted(receipt)


def verify_witness(receipt: WitnessReceipt) -> Outcome[WitnessReceipt]:
    """Verify that a witness receipt is structurally sound and internally tamper-free."""
    if not isinstance(receipt, WitnessReceipt):
        return Refused(RefusalCode.INVALID_INPUT, f"Expected WitnessReceipt, got {type(receipt)}")

    if not receipt.registration.retained:
        return Refused(
            RefusalCode.NOT_RETAINED,
            f"Witness registration '{receipt.registration.carrier_id}' is marked not retained",
        )

    if not receipt.reaccess.matches:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Witness receipt records reaccess failure (matches == False)",
        )

    exp_digest = payload_digest(receipt.registration.mark)
    if receipt.reaccess.expected_digest != exp_digest:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Registration mark digest {exp_digest} mismatch with receipt {receipt.reaccess.expected_digest}",
        )

    if receipt.reaccess.expected_digest != receipt.reaccess.observed_digest:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Reaccess expected and observed digests disagree",
        )

    receipt_body = {
        "carrier_id": receipt.registration.carrier_id,
        "occurrence": receipt.registration.occurrence,
        "evaluator_id": receipt.reaccess.evaluator_id,
        "expected_digest": receipt.reaccess.expected_digest,
        "observed_digest": receipt.reaccess.observed_digest,
        "matches": receipt.reaccess.matches,
    }
    expected_r_digest = payload_digest(receipt_body)
    if receipt.receipt_digest != expected_r_digest:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Witness receipt digest tampered: expected {expected_r_digest}, found {receipt.receipt_digest}",
        )

    return Accepted(receipt)

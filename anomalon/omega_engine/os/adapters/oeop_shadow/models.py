"""Typed models for bounded OEOS shadow evaluation and replay receipts."""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass
from typing import Any

from anomalon.omega_engine.pfp.domain.shared_kernel.authority_effect import AuthorityEffect

DIGEST_PATTERN = re.compile(r"^sha256:[0-9a-f]{64}$")
ID_PATTERN = re.compile(r"^[a-z0-9_\-]+$")


def _validate_id(val: str, label: str) -> str:
    if type(val) is not str or not ID_PATTERN.fullmatch(val):
        raise ValueError(f"{label} must match ^[a-z0-9_\\-]+$, got {val!r}")
    return val


def _validate_digest(val: str, label: str) -> str:
    if type(val) is not str or not DIGEST_PATTERN.fullmatch(val):
        raise ValueError(f"{label} must match sha256:[0-9a-f]{{64}}, got {val!r}")
    return val


def _validate_authority_none(val: str, label: str) -> str:
    if val != AuthorityEffect.NONE.value and val != "None":
        raise ValueError(f"{label} authority_effect must be 'None', got {val!r}")
    return "None"


@dataclass(frozen=True)
class HostCapability:
    """Bounded read-only permission supplied to the shadow evaluator."""

    capability_id: str
    resource_kind: str
    max_bytes: int = 10_485_760  # 10 MB default
    timeout_seconds: float = 30.0
    read_only: bool = True
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_id(self.capability_id, "HostCapability.capability_id")
        _validate_id(self.resource_kind, "HostCapability.resource_kind")
        if type(self.max_bytes) is not int or self.max_bytes <= 0:
            raise ValueError("max_bytes must be a positive integer")
        if (
            type(self.timeout_seconds) not in (int, float)
            or not math.isfinite(self.timeout_seconds)
            or self.timeout_seconds <= 0
        ):
            raise ValueError("timeout_seconds must be a positive finite number")
        if type(self.read_only) is not bool:
            raise ValueError("read_only must be a boolean")
        _validate_authority_none(self.authority_effect, "HostCapability")

    def to_dict(self) -> dict[str, Any]:
        return {
            "capability_id": self.capability_id,
            "resource_kind": self.resource_kind,
            "max_bytes": self.max_bytes,
            "timeout_seconds": self.timeout_seconds,
            "read_only": self.read_only,
            "authority_effect": self.authority_effect,
        }

    @property
    def canonical_digest(self) -> str:
        """Bind every capability field into one canonical digest."""
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":")).encode("utf-8")
        return f"sha256:{hashlib.sha256(payload).hexdigest()}"


@dataclass(frozen=True)
class ApplicationReceipt:
    """Durable receipt for deterministic shadow evaluation, not host execution."""

    receipt_id: str
    licensed_term_id: str
    capability_id: str
    capability_digest: str
    input_digest: str
    status: str
    output_digest: str
    execution_time_seconds: float
    bytes_processed: int
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_id(self.receipt_id, "ApplicationReceipt.receipt_id")
        _validate_digest(self.licensed_term_id, "ApplicationReceipt.licensed_term_id")
        _validate_id(self.capability_id, "ApplicationReceipt.capability_id")
        _validate_digest(self.capability_digest, "ApplicationReceipt.capability_digest")
        _validate_digest(self.input_digest, "ApplicationReceipt.input_digest")
        if self.status != "SUCCESS":
            raise ValueError("ApplicationReceipt.status must be 'SUCCESS'")
        _validate_digest(self.output_digest, "ApplicationReceipt.output_digest")
        if (
            type(self.execution_time_seconds) not in (int, float)
            or not math.isfinite(self.execution_time_seconds)
            or self.execution_time_seconds < 0
        ):
            raise ValueError("execution_time_seconds must be a non-negative finite number")
        if type(self.bytes_processed) is not int or self.bytes_processed < 0:
            raise ValueError("bytes_processed must be a non-negative integer")
        _validate_authority_none(self.authority_effect, "ApplicationReceipt")

    def to_dict(self) -> dict[str, Any]:
        return {
            "receipt_id": self.receipt_id,
            "licensed_term_id": self.licensed_term_id,
            "capability_id": self.capability_id,
            "capability_digest": self.capability_digest,
            "input_digest": self.input_digest,
            "status": self.status,
            "output_digest": self.output_digest,
            "execution_time_seconds": self.execution_time_seconds,
            "bytes_processed": self.bytes_processed,
            "authority_effect": self.authority_effect,
        }


@dataclass(frozen=True)
class ReplayReceipt:
    """Receipt reporting whether all bound shadow-evaluation fields replay."""

    replay_id: str
    original_receipt_id: str
    verified: bool
    recomputed_digest: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_id(self.replay_id, "ReplayReceipt.replay_id")
        _validate_id(self.original_receipt_id, "ReplayReceipt.original_receipt_id")
        if type(self.verified) is not bool:
            raise ValueError("ReplayReceipt.verified must be a boolean")
        _validate_digest(self.recomputed_digest, "ReplayReceipt.recomputed_digest")
        _validate_authority_none(self.authority_effect, "ReplayReceipt")

    def to_dict(self) -> dict[str, Any]:
        return {
            "replay_id": self.replay_id,
            "original_receipt_id": self.original_receipt_id,
            "verified": self.verified,
            "recomputed_digest": self.recomputed_digest,
            "authority_effect": self.authority_effect,
        }

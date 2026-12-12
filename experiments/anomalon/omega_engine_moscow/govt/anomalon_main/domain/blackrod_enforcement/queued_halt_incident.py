"""Retained queued-halt intent and latest readback. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

from .queued_halt_warrant import QueuedHaltMandate, QueuedHaltRequest, parse_time
from .task_observation import (
    TaskObservation,
    observed_cancellation_matches,
    require_queued_target,
)

FINAL_STATUSES = frozenset({"REFUSED", "OBSERVED_APPLIED"})
STATUSES = FINAL_STATUSES | {"REQUESTED", "UNKNOWN"}


@dataclass(frozen=True, slots=True)
class QueuedHaltIncident:
    request: QueuedHaltRequest
    mandate: QueuedHaltMandate
    before: TaskObservation
    status: str
    revision: int
    after: TaskObservation | None
    residual_code: str
    created_at: str
    updated_at: str

    def __post_init__(self) -> None:
        if type(self.request) is not QueuedHaltRequest or type(self.mandate) is not QueuedHaltMandate:
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")
        if self.request.delegation_digest != self.mandate.canonical_digest:
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")
        if (self.request.delegation_id, self.request.principal_id) != (self.mandate.delegation_id, self.mandate.principal_id):
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")
        require_queued_target(self.before, self.request, self.mandate)
        self._validate_result()
        parse_time(self.created_at)
        parse_time(self.updated_at)

    def _validate_result(self) -> None:
        if type(self.status) is not str or self.status not in STATUSES:
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")
        if type(self.revision) is not int or not 1 <= self.revision < 2**63:
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")
        if type(self.residual_code) is not str or not 1 <= len(self.residual_code) <= 128:
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")
        if self.after is not None and type(self.after) is not TaskObservation:
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")
        if self.status == "OBSERVED_APPLIED" and not observed_cancellation_matches(
            self.before, self.after, self.request, self.mandate
        ):
            raise DomainInvariantError("QUEUED_HALT_EFFECT_UNCONFIRMED")
        if self.status in {"REQUESTED", "REFUSED"} and self.after is not None:
            raise DomainInvariantError("INVALID_QUEUED_HALT_INCIDENT")

    def to_payload(self) -> dict:
        return {
            "request": self.request.to_payload(), "mandate": self.mandate.to_payload(),
            "before": self.before.to_payload(), "status": self.status, "revision": self.revision,
            "after": None if self.after is None else self.after.to_payload(),
            "residual_code": self.residual_code,
            "created_at": self.created_at, "updated_at": self.updated_at,
            "authority_effect": "None",
        }

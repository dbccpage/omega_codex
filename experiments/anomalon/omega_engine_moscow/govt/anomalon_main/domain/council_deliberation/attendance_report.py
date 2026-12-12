"""Operator-reported attendance, separate from voting evidence. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.council_deliberation.decision import (
    DecisionContext,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

GUEST_VOCABULARY = "standing-invitations-v1"
INVITED_GUESTS = ("blackrod", "woland-retinue", "yeshua-ha-notsri", "god-open-invitation")


@dataclass(frozen=True, slots=True)
class AttendanceCommand:
    target_type: str
    target_id: str
    presence: str
    previous_report_sequence: int | None = None
    note: str = ""

    def __post_init__(self) -> None:
        if type(self.target_type) is not str or self.target_type not in ("SEAT", "INVITED_GUEST"):
            raise DomainInvariantError("INVALID_ATTENDANCE_TARGET")
        require_identifier(self.target_id)
        if self.target_type == "INVITED_GUEST" and self.target_id not in INVITED_GUESTS:
            raise DomainInvariantError("ATTENDANCE_TARGET_UNKNOWN")
        if type(self.presence) is not str or self.presence not in ("PRESENT", "ABSENT", "UNKNOWN"):
            raise DomainInvariantError("INVALID_ATTENDANCE_PRESENCE")
        previous = self.previous_report_sequence
        if previous is not None and (type(previous) is not int or previous < 1):
            raise DomainInvariantError("INVALID_ATTENDANCE_PREDECESSOR")
        self._validate_note()

    def _validate_note(self) -> None:
        if type(self.note) is not str:
            raise DomainInvariantError("INVALID_ATTENDANCE_NOTE")
        try:
            if len(self.note.encode("utf-8")) > 8192:
                raise DomainInvariantError("INVALID_ATTENDANCE_NOTE")
        except UnicodeError as exc:
            raise DomainInvariantError("INVALID_ATTENDANCE_NOTE") from exc

    @property
    def target(self) -> tuple[str, str]:
        return self.target_type, self.target_id

    def validate_target(self, context: DecisionContext) -> None:
        if type(context) is not DecisionContext:
            raise DomainInvariantError("DECISION_CONTEXT_REQUIRED")
        if self.target_type == "SEAT" and self.target_id not in {seat.seat_id for seat in context.seats}:
            raise DomainInvariantError("ATTENDANCE_TARGET_UNKNOWN")

    def to_payload(self) -> dict:
        return {
            "target_type": self.target_type, "target_id": self.target_id,
            "presence": self.presence, "previous_report_sequence": self.previous_report_sequence,
            "note": self.note,
        }

    def digest(self, session_id: str, context_digest: Digest, request_id: str) -> Digest:
        require_identifier(session_id)
        require_identifier(request_id)
        if type(context_digest) is not Digest or context_digest != Digest.sha256(context_digest):
            raise DomainInvariantError("INVALID_CONTEXT_DIGEST")
        return content_digest(canonical_bytes({
            "schema": "oegov-attendance-command-v1", "session_id": session_id,
            "context_digest": context_digest.value, "request_id": request_id, **self.to_payload(),
        }))


@dataclass(frozen=True, slots=True)
class AttendanceReport:
    sequence: int
    request_id: str
    command: AttendanceCommand
    command_digest: Digest

    def __post_init__(self) -> None:
        if type(self.sequence) is not int or self.sequence < 1:
            raise DomainInvariantError("INVALID_ATTENDANCE_SEQUENCE")
        require_identifier(self.request_id)
        if type(self.command) is not AttendanceCommand:
            raise DomainInvariantError("INVALID_ATTENDANCE_COMMAND")
        self.command.__post_init__()
        if type(self.command_digest) is not Digest or self.command_digest != Digest.sha256(self.command_digest):
            raise DomainInvariantError("INVALID_ATTENDANCE_DIGEST")

    def to_payload(self) -> dict:
        return {
            "sequence": self.sequence, "request_id": self.request_id,
            **self.command.to_payload(), "command_digest": self.command_digest.value,
        }


def _validate_report(
    report: AttendanceReport, sequence: int, session_id: str, context: DecisionContext,
    latest: dict[tuple[str, str], AttendanceReport],
) -> None:
    if type(report) is not AttendanceReport:
        raise DomainInvariantError("INVALID_ATTENDANCE_HISTORY")
    report.__post_init__()
    command = report.command
    command.validate_target(context)
    previous = latest.get(command.target)
    if (report.sequence != sequence
            or command.previous_report_sequence != (previous.sequence if previous else None)
            or report.command_digest != command.digest(session_id, context.digest, report.request_id)):
        raise DomainInvariantError("INVALID_ATTENDANCE_HISTORY")


def validate_attendance_history(
    reports: tuple[AttendanceReport, ...], session_id: str, context: DecisionContext | None,
) -> dict[tuple[str, str], AttendanceReport]:
    """Validate the sole stored history and derive latest reports without inferring presence."""
    try:
        require_identifier(session_id)
        if type(reports) is not tuple or (reports and type(context) is not DecisionContext):
            raise DomainInvariantError("INVALID_ATTENDANCE_HISTORY")
        latest: dict[tuple[str, str], AttendanceReport] = {}
        request_ids: set[str] = set()
        for sequence, report in enumerate(reports, 1):
            _validate_report(report, sequence, session_id, context, latest)
            if report.request_id in request_ids:
                raise DomainInvariantError("INVALID_ATTENDANCE_HISTORY")
            request_ids.add(report.request_id)
            latest[report.command.target] = report
        return latest
    except DomainInvariantError as exc:
        raise DomainInvariantError("INVALID_ATTENDANCE_HISTORY") from exc

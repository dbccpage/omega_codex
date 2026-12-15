"""
--- yaml
title: audit
file_name: audit.py
file_location: ~/anomalon/anomalon_kernel/agents/security/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Security Audit Logging Module.

STORY-021-005: Add Security Audit Logging

Per MCP_SERVER_SECURE_ARCH_PATTERNS.md V-004:
- Security-relevant events logged distinctly from operational logs
- All write operations logged with tool name, paths, caller
- Authentication failures logged (when auth added)
- Logs include event_type: "security"

This module provides:
- Dedicated security logger with structlog
- Audit functions for security-relevant operations
- Consistent event format for incident detection

Usage:
    from anomalon_kernel.agents.security import audit_scaffold, audit_evaluation_start

    audit_scaffold(
        slug="fastapi-endpoint",
        templates=templates,
        dry_run=False,
        success=True,
        files_written=["src/api/users.py"],
    )
"""

from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from typing import Any

import structlog


class SecurityEvent(str, Enum):
    """Security event types for audit logging."""

    # File operations
    FILE_WRITE = "file_write"
    FILE_SCAFFOLD = "scaffold_attempt"
    FILE_SCAFFOLD_SUCCESS = "scaffold_success"
    FILE_SCAFFOLD_FAILURE = "scaffold_failure"

    # Evaluation operations
    EVAL_START = "evaluation_start"
    EVAL_END = "evaluation_end"
    EVAL_FAILURE = "evaluation_failure"

    # Authentication (future)
    AUTH_FAILURE = "auth_failure"
    AUTH_SUCCESS = "auth_success"

    # Authorization (future)
    AUTHZ_DENIED = "authz_denied"

    # Anomalies
    PATH_TRAVERSAL_ATTEMPT = "path_traversal_attempt"
    INJECTION_ATTEMPT = "injection_attempt"


@dataclass
class AuditContext:
    """Context for audit events."""

    tool: str
    caller: str = "unknown"  # Will be populated when auth is implemented
    timestamp: str = field(default_factory=lambda: datetime.now(timezone.utc).isoformat())
    session_id: str | None = None
    request_id: str | None = None


# Security logger instance - dedicated to security events
_security_logger: structlog.BoundLogger | None = None


def get_security_logger() -> structlog.BoundLogger:
    """Get the dedicated security logger.

    Returns a structlog logger configured for security audit events.
    All events are tagged with event_type="security" for easy filtering.
    """
    global _security_logger
    if _security_logger is None:
        _security_logger = structlog.get_logger("security").bind(event_type="security")
    return _security_logger


def audit_security_event(
    event: SecurityEvent,
    tool: str,
    *,
    caller: str = "unknown",
    success: bool = True,
    details: dict[str, Any] | None = None,
    **extra: Any,
) -> None:
    """Log a security audit event.

    Args:
        event: The type of security event
        tool: The MCP tool that triggered the event
        caller: The caller identity (when auth implemented)
        success: Whether the operation succeeded
        details: Additional structured details
        **extra: Additional key-value pairs to log
    """
    logger = get_security_logger()

    log_data: dict[str, Any] = {
        "security_event": event.value,  # Renamed to avoid conflict with structlog's 'event' param
        "tool": tool,
        "caller": caller,
        "success": success,
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }

    if details:
        log_data["details"] = details

    log_data.update(extra)

    if success:
        logger.info(event.value, **log_data)
    else:
        logger.warning(event.value, **log_data)


def audit_scaffold(
    slug: str,
    templates: list[dict[str, Any]],
    dry_run: bool,
    success: bool,
    files_written: list[str] | None = None,
    error: str | None = None,
    caller: str = "unknown",
) -> None:
    """Audit a skills_scaffold operation.

    Per V-004: Log all write operations with tool name, paths, caller.

    Args:
        slug: The skill being scaffolded (sdlc.agents.skills.slug)
        templates: Template configurations requested
        dry_run: Whether this was a dry run
        success: Whether the scaffold succeeded
        files_written: List of file paths written (if not dry_run)
        error: Error message if failed
        caller: The caller identity
    """
    event = SecurityEvent.FILE_SCAFFOLD_SUCCESS if success else SecurityEvent.FILE_SCAFFOLD_FAILURE
    paths = [t.get("output_path", "unknown") for t in templates]

    details: dict[str, Any] = {
        "slug": slug,
        "requested_paths": paths,
        "dry_run": dry_run,
        "template_count": len(templates),
    }

    if files_written:
        details["files_written"] = files_written
        details["files_written_count"] = len(files_written)

    if error:
        details["error"] = error

    audit_security_event(
        event=event,
        tool="skills_scaffold",
        caller=caller,
        success=success,
        details=details,
    )


def audit_file_write(
    tool: str,
    path: str,
    success: bool,
    caller: str = "unknown",
    error: str | None = None,
) -> None:
    """Audit a file write operation.

    Args:
        tool: The tool performing the write
        path: The file path being written
        success: Whether the write succeeded
        caller: The caller identity
        error: Error message if failed
    """
    details: dict[str, Any] = {"path": path}
    if error:
        details["error"] = error

    audit_security_event(
        event=SecurityEvent.FILE_WRITE,
        tool=tool,
        caller=caller,
        success=success,
        details=details,
    )


def audit_evaluation_start(
    agent_code: str,
    task_code: str,
    sprint_id: int,
    start_client_request_id: str,
    success: bool,
    evaluation_id: str | None = None,
    error: str | None = None,
    caller: str = "unknown",
) -> None:
    """Audit an evaluation START (BLOB1) submission.

    Args:
        agent_code: The agent submitting the evaluation
        task_code: The task being evaluated
        sprint_id: The sprint number
        start_client_request_id: Idempotency key
        success: Whether the submission succeeded
        evaluation_id: The created evaluation ID
        error: Error message if failed
        caller: The caller identity
    """
    event = SecurityEvent.EVAL_START if success else SecurityEvent.EVAL_FAILURE

    details: dict[str, Any] = {
        "agent_code": agent_code,
        "task_code": task_code,
        "sprint_id": sprint_id,
        "start_client_request_id": start_client_request_id,
        "phase": "start",
    }

    if evaluation_id:
        details["evaluation_id"] = evaluation_id

    if error:
        details["error"] = error

    audit_security_event(
        event=event,
        tool="submit_evaluation_start",
        caller=caller,
        success=success,
        details=details,
    )


def audit_evaluation_end(
    agent_code: str,
    start_client_request_id: str | None,
    end_client_request_id: str,
    success: bool,
    brier_score: float | None = None,
    evaluation_id: str | None = None,
    error: str | None = None,
    caller: str = "unknown",
) -> None:
    """Audit an evaluation END (BLOB2) submission.

    Args:
        agent_code: The agent submitting the evaluation
        start_client_request_id: Link to BLOB1
        end_client_request_id: Idempotency key for BLOB2
        success: Whether the submission succeeded
        brier_score: The computed Brier score
        evaluation_id: The created evaluation ID
        error: Error message if failed
        caller: The caller identity
    """
    event = SecurityEvent.EVAL_END if success else SecurityEvent.EVAL_FAILURE

    details: dict[str, Any] = {
        "agent_code": agent_code,
        "end_client_request_id": end_client_request_id,
        "phase": "end",
    }

    if start_client_request_id:
        details["start_client_request_id"] = start_client_request_id

    if brier_score is not None:
        details["brier_score"] = brier_score

    if evaluation_id:
        details["evaluation_id"] = evaluation_id

    if error:
        details["error"] = error

    audit_security_event(
        event=event,
        tool="submit_evaluation_end",
        caller=caller,
        success=success,
        details=details,
    )


def audit_auth_failure(
    tool: str,
    reason: str,
    caller: str = "unknown",
    request_id: str | None = None,
) -> None:
    """Audit an authentication failure.

    This is a placeholder for when authentication is implemented (Sprint 022).

    Args:
        tool: The tool that was attempted
        reason: Why authentication failed
        caller: The attempted caller identity
        request_id: Request identifier if available
    """
    details: dict[str, Any] = {"reason": reason}
    if request_id:
        details["request_id"] = request_id

    audit_security_event(
        event=SecurityEvent.AUTH_FAILURE,
        tool=tool,
        caller=caller,
        success=False,
        details=details,
    )


def audit_path_traversal_attempt(
    tool: str,
    attempted_path: str,
    caller: str = "unknown",
) -> None:
    """Audit a path traversal attempt.

    Args:
        tool: The tool where the attempt was detected
        attempted_path: The malicious path that was attempted
        caller: The caller identity
    """
    audit_security_event(
        event=SecurityEvent.PATH_TRAVERSAL_ATTEMPT,
        tool=tool,
        caller=caller,
        success=False,
        details={"attempted_path": attempted_path},
    )


def audit_injection_attempt(
    tool: str,
    injection_type: str,
    payload_preview: str,
    caller: str = "unknown",
) -> None:
    """Audit an injection attempt (template, SQL, etc).

    Args:
        tool: The tool where the attempt was detected
        injection_type: Type of injection (e.g., "template", "sql")
        payload_preview: Truncated preview of the malicious payload
        caller: The caller identity
    """
    audit_security_event(
        event=SecurityEvent.INJECTION_ATTEMPT,
        tool=tool,
        caller=caller,
        success=False,
        details={
            "injection_type": injection_type,
            "payload_preview": payload_preview[:100] if payload_preview else "",
        },
    )

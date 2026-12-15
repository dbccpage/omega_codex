"""
--- yaml
title: api
file_name: api.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/logging/api.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Logging API for frontend debugging.
"""

from __future__ import annotations

import uuid
from typing import Any, Dict, Optional

from fastapi import APIRouter, Depends, Query
from pydantic import BaseModel
from sqlalchemy.orm import Session

from anomalon_kernel.infrastructure.database import get_sdlc_session
from anomalon_kernel.infrastructure.logging.application_log_service import ApplicationLogService
from anomalon_kernel.infrastructure.logging.logging_config import correlation_id_ctx, get_run_id

router = APIRouter(prefix="/api/logs", tags=["logs"])


class LogEntry(BaseModel):
    """Log entry from frontend."""

    level: str = "info"  # debug, info, warn, error
    source: str = "frontend"
    component: Optional[str] = None  # e.g., "UpdateStatus", "SelectProfile"
    action: Optional[str] = None  # e.g., "click", "api_call", "init"
    message: str
    details: Optional[Dict[str, Any]] = None
    session_id: Optional[int] = None
    profile_id: Optional[int] = None
    correlation_id: Optional[str] = None  # Frontend-generated correlation ID
    run_id: Optional[str] = None  # Frontend run ID (from app startup)
    error_message: Optional[str] = None
    error_stack: Optional[str] = None


class LogResponse(BaseModel):
    """Response for log operations."""

    success: bool
    log_id: Optional[int] = None
    message: str


class LogResponseWithCorrelation(LogResponse):
    """Extended response with correlation ID."""

    correlation_id: Optional[str] = None
    run_id: Optional[str] = None


def _enrich_log_details(entry: LogEntry, correlation_id: str, backend_run_id: str) -> Dict[str, Any]:
    """Enrich log details with correlation info."""
    enriched_details: Dict[str, Any] = dict(entry.details) if entry.details else {}
    enriched_details["correlation_id"] = correlation_id
    enriched_details["frontend_run_id"] = entry.run_id
    enriched_details["backend_run_id"] = backend_run_id
    return enriched_details


@router.post("", response_model=LogResponseWithCorrelation)
def create_log(entry: LogEntry, db: Session = Depends(get_sdlc_session)) -> LogResponseWithCorrelation:
    """Create a new log entry with correlation ID support."""
    # Generate or use provided correlation_id
    request_correlation_id = entry.correlation_id or correlation_id_ctx.get() or str(uuid.uuid4())[:8]
    backend_run_id = get_run_id()
    
    service = ApplicationLogService(db)

    try:
        details_json = _enrich_log_details(entry, request_correlation_id, backend_run_id)

        log_entry = service.create_log(
            level=entry.level,
            message=entry.message,
            source=entry.source,
            component=entry.component,
            action=entry.action,
            details=details_json,
            session_id=entry.session_id,
            profile_id=entry.profile_id,
            error_message=entry.error_message,
            error_stack=entry.error_stack,
        )
        
        return LogResponseWithCorrelation(
            success=True,
            log_id=log_entry.log_id,
            message="Log created",
            correlation_id=request_correlation_id,
            run_id=backend_run_id,
        )
    except Exception as e:
        return LogResponseWithCorrelation(
            success=False,
            message=f"Failed to create log: {str(e)}",
            correlation_id=request_correlation_id,
            run_id=backend_run_id,
        )


@router.get("")
def get_logs(
    limit: int = Query(default=100, le=1000),
    level: Optional[str] = None,
    component: Optional[str] = None,
    since_minutes: Optional[int] = None,
    db: Session = Depends(get_sdlc_session),
) -> Dict[str, Any]:
    """Get recent logs for debugging."""
    service = ApplicationLogService(db)
    
    logs = service.get_logs(
        limit=limit,
        level=level,
        component=component,
        since_minutes=since_minutes
    )

    return {
        "logs": [
            l.to_dict() for l in logs
        ],
        "count": len(logs),
    }


@router.delete("")
def clear_logs(
    older_than_hours: int = Query(default=24), db: Session = Depends(get_sdlc_session)
) -> Dict[str, Any]:
    """Clear old logs."""
    service = ApplicationLogService(db)
    deleted = service.clear_old_logs(older_than_hours)
    return {"deleted": deleted, "message": f"Deleted {deleted} logs older than {older_than_hours} hours"}

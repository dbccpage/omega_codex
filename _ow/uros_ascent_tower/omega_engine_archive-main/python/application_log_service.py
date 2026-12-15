"""
--- yaml
title: application_log_service
file_name: application_log_service.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/logging/application_log_service.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Application Log Service.

Handles persistence and retrieval of application logs.
"""
from typing import Any, Dict, List, Optional
from datetime import timedelta

from sqlalchemy import delete, select, func
from sqlalchemy.orm import Session

from anomalon_kernel.infrastructure.logging.models import ApplicationLog


class ApplicationLogService:
    """Service for managing application logs (Synchronous)."""

    def __init__(self, session: Session):
        self.session = session

    def create_log(
        self,
        level: str,
        message: str,
        source: str = "frontend",
        component: Optional[str] = None,
        action: Optional[str] = None,
        details: Optional[Dict[str, Any]] = None,
        session_id: Optional[int] = None,
        profile_id: Optional[int] = None,
        error_message: Optional[str] = None,
        error_stack: Optional[str] = None,
    ) -> ApplicationLog:
        """Create a new log entry."""
        log_entry = ApplicationLog(
            level=level,
            message=message,
            source=source,
            component=component,
            action=action,
            details=details,
            session_id=session_id,
            profile_id=profile_id,
            error_message=error_message,
            error_stack=error_stack,
        )
        self.session.add(log_entry)
        self.session.commit()
        self.session.refresh(log_entry)
        return log_entry

    def get_logs(
        self,
        limit: int = 100,
        level: Optional[str] = None,
        component: Optional[str] = None,
        since_minutes: Optional[int] = None,
    ) -> List[ApplicationLog]:
        """Get recent logs."""
        stmt = select(ApplicationLog).order_by(ApplicationLog.created_at.desc()).limit(limit)

        if level:
            stmt = stmt.where(ApplicationLog.level == level)
        
        if component:
            stmt = stmt.where(ApplicationLog.component == component)
        
        if since_minutes:
            cutoff = func.now() - timedelta(minutes=since_minutes)
            stmt = stmt.where(ApplicationLog.created_at > cutoff)

        result = self.session.execute(stmt)
        return list(result.scalars().all())

    def clear_old_logs(self, older_than_hours: int) -> int:
        """Delete logs older than X hours."""
        cutoff = func.now() - timedelta(hours=older_than_hours)
        stmt = delete(ApplicationLog).where(ApplicationLog.created_at < cutoff)
        result = self.session.execute(stmt)
        self.session.commit()
        return result.rowcount

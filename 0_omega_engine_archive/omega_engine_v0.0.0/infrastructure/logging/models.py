"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/logging/models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Application Log Models.
"""
from datetime import datetime
from typing import Any, Dict, Optional

from sqlalchemy import JSON, DateTime, Integer, String, func
from sqlalchemy.orm import Mapped, mapped_column

from anomalon_kernel.infrastructure.connections.db_connections import get_database_registry

Base = get_database_registry().base


class ApplicationLog(Base):
    """
    Application Log Entry.
    
    Persists logs from the frontend/API for debugging and auditing.
    """

    __tablename__ = "application_logs"

    log_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    created_at: Mapped[datetime] = mapped_column(DateTime(timezone=True), server_default=func.now())
    level: Mapped[str] = mapped_column(String(50), default="info")
    source: Mapped[str] = mapped_column(String(100), default="frontend")
    component: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    action: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    message: Mapped[str] = mapped_column(String, nullable=False)
    details: Mapped[Optional[Dict[str, Any]]] = mapped_column(JSON, nullable=True)
    session_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    profile_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    error_message: Mapped[Optional[str]] = mapped_column(String, nullable=True)
    error_stack: Mapped[Optional[str]] = mapped_column(String, nullable=True)

    def to_dict(self) -> Dict[str, Any]:
        """Convert to dictionary."""
        return {
            "log_id": self.log_id,
            "created_at": self.created_at.isoformat() if self.created_at else None,
            "level": self.level,
            "source": self.source,
            "component": self.component,
            "action": self.action,
            "message": self.message,
            "details": self.details,
            "session_id": self.session_id,
            "profile_id": self.profile_id,
            "error_message": self.error_message,
        }

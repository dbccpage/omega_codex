"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/application/services/auth/models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Auth Schema SQLAlchemy Models (SQLAlchemy 2.0 style)

Authentication and authorization management.

Tables:
- auth.users - User accounts with RBAC
- auth.api_keys - API key management with SHA-256 hashing
- auth.auth_audit_log - Authentication audit trail
"""

from datetime import datetime
from typing import Any, Optional

from sqlalchemy import Boolean, ForeignKey, Integer, String, Text
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.orm import Mapped, mapped_column, relationship

from backend.auth.db import SCHEMA, Base


class User(Base):
    """User accounts with role-based access control."""

    __tablename__ = "users"
    __table_args__ = {"schema": SCHEMA}

    user_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    username: Mapped[str] = mapped_column(String(100), unique=True)
    email: Mapped[str] = mapped_column(String(200), unique=True)
    role: Mapped[str] = mapped_column(String(20), default="read-only")  # admin, developer, read-only
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow, onupdate=datetime.utcnow)
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)

    # Relationships
    api_keys: Mapped[list["APIKey"]] = relationship(back_populates="user", cascade="all, delete-orphan")
    audit_logs: Mapped[list["AuthAuditLog"]] = relationship(back_populates="user")

    def __repr__(self) -> str:
        return f"<User {self.username}: {self.role}>"

    def has_permission(self, required_role: str) -> bool:
        """Check if user has required permission level."""
        role_hierarchy = {"read-only": 0, "developer": 1, "admin": 2}
        user_level = role_hierarchy.get(self.role, 0)
        required_level = role_hierarchy.get(required_role, 0)
        return user_level >= required_level


class APIKey(Base):
    """API key management with SHA-256 hashing."""

    __tablename__ = "api_keys"
    __table_args__ = {"schema": SCHEMA}

    key_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    user_id: Mapped[int] = mapped_column(ForeignKey(f"{SCHEMA}.users.user_id", ondelete="CASCADE"))
    key_hash: Mapped[str] = mapped_column(String(64), unique=True)  # SHA-256 hash
    key_prefix: Mapped[str] = mapped_column(String(10))  # Display first 8 chars
    name: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)  # User-defined name
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    last_used_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    expires_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    is_active: Mapped[bool] = mapped_column(Boolean, default=True)
    scopes: Mapped[list[Any]] = mapped_column(JSONB, default=list)  # Future: fine-grained permissions

    # Relationships
    user: Mapped["User"] = relationship(back_populates="api_keys")
    audit_logs: Mapped[list["AuthAuditLog"]] = relationship(back_populates="api_key")

    def __repr__(self) -> str:
        return f"<APIKey {self.key_prefix}*** for user:{self.user_id}>"

    def is_valid(self) -> bool:
        """Check if API key is valid (active and not expired)."""
        if not self.is_active:
            return False
        if self.expires_at and datetime.utcnow() > self.expires_at:
            return False
        return True


class AuthAuditLog(Base):
    """Authentication audit trail."""

    __tablename__ = "auth_audit_log"
    __table_args__ = {"schema": SCHEMA}

    log_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    user_id: Mapped[Optional[int]] = mapped_column(
        ForeignKey(f"{SCHEMA}.users.user_id", ondelete="SET NULL"), nullable=True
    )
    key_id: Mapped[Optional[int]] = mapped_column(
        ForeignKey(f"{SCHEMA}.api_keys.key_id", ondelete="SET NULL"), nullable=True
    )
    endpoint: Mapped[str] = mapped_column(String(200))
    method: Mapped[str] = mapped_column(String(10))
    status_code: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    ip_address: Mapped[Optional[str]] = mapped_column(String(45), nullable=True)  # INET in DB
    user_agent: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    timestamp: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    user: Mapped[Optional["User"]] = relationship(back_populates="audit_logs")
    api_key: Mapped[Optional["APIKey"]] = relationship(back_populates="audit_logs")

    def __repr__(self) -> str:
        return f"<AuthAuditLog {self.log_id}: {self.method} {self.endpoint} -> {self.status_code}>"

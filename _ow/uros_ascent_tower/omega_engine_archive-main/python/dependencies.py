"""
--- yaml
title: dependencies
file_name: dependencies.py
file_location: ~/anomalon/anomalon_kernel/application/services/auth/dependencies.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
FastAPI Authentication Dependencies

Provides FastAPI dependencies for API key authentication
and role-based access control.
"""

import logging
from datetime import datetime
from typing import Callable

from fastapi import Depends, HTTPException, Request, status
from fastapi.security import HTTPAuthorizationCredentials, HTTPBearer
from sqlalchemy.orm import Session

from backend.auth.api_key_auth import verify_api_key
from backend.auth.models import AuthAuditLog, User
from anomalon_kernel.infrastructure.database import get_auth_session

log = logging.getLogger(__name__)

# HTTP Bearer token authentication scheme
security = HTTPBearer()


async def get_current_user(
    request: Request,
    credentials: HTTPAuthorizationCredentials = Depends(security),
    db: Session = Depends(get_auth_session),
) -> User:
    """
    FastAPI dependency to get current authenticated user.

    Usage:
        @router.get("/protected")
        async def protected_endpoint(user: User = Depends(get_current_user)):
            return {"user": user.username}

    Args:
        request: FastAPI request object (for audit logging)
        credentials: HTTP Bearer token from Authorization header
        db: Database session

    Returns:
        Authenticated User object

    Raises:
        HTTPException: 401 if authentication fails
    """
    api_key = credentials.credentials

    # Verify API key
    user = verify_api_key(db, api_key)

    if not user:
        # Log failed authentication attempt
        _log_auth_attempt(
            db=db,
            request=request,
            user_id=None,
            status_code=401,
        )

        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Invalid API key",
            headers={"WWW-Authenticate": "Bearer"},
        )

    # Log successful authentication
    _log_auth_attempt(
        db=db,
        request=request,
        user_id=user.user_id,
        status_code=200,
    )

    return user


def require_role(required_role: str) -> Callable:
    """
    Factory function to create role-based access control dependency.

    Usage:
        @router.post("/admin-only")
        async def admin_endpoint(
            user: User = Depends(require_role("admin"))
        ):
            return {"message": "Admin access granted"}

    Args:
        required_role: Required role ('admin', 'developer', 'read-only')

    Returns:
        FastAPI dependency function
    """

    async def role_checker(user: User = Depends(get_current_user)) -> User:
        """Check if user has required role."""
        if not user.has_permission(required_role):
            raise HTTPException(
                status_code=status.HTTP_403_FORBIDDEN,
                detail=f"Insufficient permissions. Required role: {required_role}",
            )
        return user

    return role_checker


def _log_auth_attempt(
    db: Session,
    request: Request,
    user_id: int | None,
    status_code: int,
) -> None:
    """
    Log authentication attempt to audit trail.

    Args:
        db: Database session
        request: FastAPI request object
        user_id: User ID (None for failed attempts)
        status_code: HTTP status code
    """
    try:
        # Extract request metadata
        client_host = request.client.host if request.client else None
        user_agent = request.headers.get("user-agent")

        # Create audit log entry
        audit_log = AuthAuditLog(
            user_id=user_id,
            endpoint=str(request.url.path),
            method=request.method,
            status_code=status_code,
            ip_address=client_host,
            user_agent=user_agent,
            timestamp=datetime.utcnow(),
        )

        db.add(audit_log)
        db.commit()
    except Exception as e:
        # Don't fail request if audit logging fails
        log.warning("Failed to log auth attempt", exc_info=e)
        db.rollback()


# Pre-configured role dependencies for common use cases
require_admin = require_role("admin")
require_developer = require_role("developer")
require_read_only = require_role("read-only")

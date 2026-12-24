"""
Authentication module for API key-based access control.

Schema: auth
Tables: users, api_keys, auth_audit_log
"""

from backend.auth.api_key_auth import (
    create_api_key,
    generate_api_key,
    hash_api_key,
    verify_api_key,
)
from backend.auth.db import SCHEMA, get_auth_session, get_db
from backend.auth.dependencies import get_current_user, require_role
from backend.auth.models import APIKey, AuthAuditLog, User

__all__ = [
    # DB
    "SCHEMA",
    "get_auth_session",
    "get_db",
    # Models
    "User",
    "APIKey",
    "AuthAuditLog",
    # API Key Auth
    "create_api_key",
    "generate_api_key",
    "hash_api_key",
    "verify_api_key",
    # Dependencies
    "get_current_user",
    "require_role",
]

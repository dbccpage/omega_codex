"""
--- yaml
title: api_key_auth
file_name: api_key_auth.py
file_location: ~/anomalon/anomalon_kernel/application/services/auth/api_key_auth.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
API Key Authentication

Provides secure API key generation, hashing, and verification
using SHA-256 for hashing and secrets for random key generation.
"""

import hashlib
import secrets
from datetime import datetime, timedelta
from typing import Optional

from sqlalchemy.orm import Session

from backend.auth.models import APIKey, User


def generate_api_key(prefix: str = "sk_live") -> str:
    """
    Generate a new API key with specified prefix.

    Format: {prefix}_{random_32_chars}
    Example: sk_live_abc123def456ghi789jkl012mno345

    Args:
        prefix: Key prefix for identification (default: sk_live)

    Returns:
        Generated API key
    """
    random_part = secrets.token_urlsafe(24)  # Generates ~32 chars base64
    return f"{prefix}_{random_part}"


def hash_api_key(api_key: str) -> str:
    """
    Hash API key using a computationally expensive KDF (PBKDF2-HMAC-SHA256).

    This treats API keys like passwords for storage purposes, making
    offline brute-force attacks significantly more expensive than a
    single SHA-256 hash.

    Args:
        api_key: Plain text API key

    Returns:
        Hex-encoded derived key
    """
    # NOTE: We use a fixed, public salt value here to keep the hash
    # deterministic without requiring schema changes for storing a
    # separate per-key salt, while still using an intentionally
    # expensive KDF instead of a single SHA-256.
    api_key_bytes = api_key.encode("utf-8")
    salt = b"api-key-kdf-salt-v1"
    iterations = 100_000
    dklen = 32  # 256-bit derived key
    derived_key = hashlib.pbkdf2_hmac(
        "sha256",
        api_key_bytes,
        salt,
        iterations,
        dklen=dklen,
    )
    return derived_key.hex()


def get_key_prefix(api_key: str) -> str:
    """
    Extract key prefix for display purposes.

    Args:
        api_key: Full API key

    Returns:
        First 8 characters of key
    """
    return api_key[:8] if len(api_key) >= 8 else api_key


def create_api_key(
    db: Session,
    user_id: int,
    name: Optional[str] = None,
    expires_in_days: Optional[int] = None,
) -> tuple[str, APIKey]:
    """
    Create new API key for user.

    Args:
        db: Database session
        user_id: User ID
        name: Optional key name for identification
        expires_in_days: Optional expiration in days (None = no expiration)

    Returns:
        Tuple of (plain_text_key, api_key_model)

    Note:
        The plain text key is returned ONLY during creation.
        It cannot be recovered later - only the hash is stored.
    """
    # Generate new API key
    plain_key = generate_api_key()
    key_hash = hash_api_key(plain_key)
    key_prefix = get_key_prefix(plain_key)

    # Calculate expiration
    expires_at = None
    if expires_in_days:
        expires_at = datetime.utcnow() + timedelta(days=expires_in_days)

    # Create database record
    api_key = APIKey(
        user_id=user_id,
        key_hash=key_hash,
        key_prefix=key_prefix,
        name=name,
        expires_at=expires_at,
        is_active=True,
    )

    db.add(api_key)
    db.commit()
    db.refresh(api_key)

    return plain_key, api_key


def verify_api_key(db: Session, api_key: str) -> Optional[User]:
    """
    Verify API key and return associated user.

    Args:
        db: Database session
        api_key: Plain text API key to verify

    Returns:
        User object if valid, None otherwise

    Note:
        Also updates last_used_at timestamp
    """
    key_hash = hash_api_key(api_key)

    # Query for API key
    db_api_key = (
        db.query(APIKey)
        .filter(APIKey.key_hash == key_hash)
        .filter(APIKey.is_active == True)  # noqa: E712
        .first()
    )

    if not db_api_key:
        return None

    # Check expiration
    if db_api_key.expires_at and datetime.utcnow() > db_api_key.expires_at:
        return None

    # Get associated user
    user = db.query(User).filter(User.user_id == db_api_key.user_id).filter(User.is_active == True).first()  # noqa: E712

    if not user:
        return None

    # Update last_used_at
    db_api_key.last_used_at = datetime.utcnow()  # type: ignore[assignment]
    db.commit()

    return user


def revoke_api_key(db: Session, key_id: int) -> bool:
    """
    Revoke (deactivate) an API key.

    Args:
        db: Database session
        key_id: API key ID to revoke

    Returns:
        True if revoked, False if not found
    """
    api_key = db.query(APIKey).filter(APIKey.key_id == key_id).first()

    if not api_key:
        return False

    api_key.is_active = False  # type: ignore[assignment]
    db.commit()

    return True


def list_user_keys(db: Session, user_id: int, include_inactive: bool = False) -> list[APIKey]:
    """
    List all API keys for a user.

    Args:
        db: Database session
        user_id: User ID
        include_inactive: Include revoked/expired keys

    Returns:
        List of APIKey objects (without plain text keys)
    """
    query = db.query(APIKey).filter(APIKey.user_id == user_id)

    if not include_inactive:
        query = query.filter(APIKey.is_active == True)  # noqa: E712

    return query.order_by(APIKey.created_at.desc()).all()

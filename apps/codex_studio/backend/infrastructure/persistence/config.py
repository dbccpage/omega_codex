"""Database configuration for Codex Studio PostgreSQL persistence."""

from __future__ import annotations

from dataclasses import dataclass
import os

DEFAULT_DATABASE_URL = "postgresql+psycopg://postgres@127.0.0.1:5432/codex_studio"
DEFAULT_SCHEMA = "codex_studio"


@dataclass(frozen=True, slots=True)
class PersistenceConfig:
    """Explicit persistence settings resolved at startup."""

    database_url: str = DEFAULT_DATABASE_URL
    schema_name: str = DEFAULT_SCHEMA
    echo_sql: bool = False

    @classmethod
    def from_env(cls) -> PersistenceConfig:
        """Read database URL from CODEX_STUDIO_DATABASE_URL or fall back to localhost."""
        raw_url = os.environ.get("CODEX_STUDIO_DATABASE_URL", DEFAULT_DATABASE_URL).strip()
        return cls(database_url=raw_url or DEFAULT_DATABASE_URL)


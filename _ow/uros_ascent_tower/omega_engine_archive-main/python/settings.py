"""
--- yaml
title: settings
file_name: settings.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/settings.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Application configuration using pydantic-settings.
Loads from environment variables and .env file.
"""

from functools import lru_cache

from pydantic_settings import BaseSettings, SettingsConfigDict


class Settings(BaseSettings):
    """Application settings loaded from environment."""

    model_config = SettingsConfigDict(
        env_file=".env",
        env_file_encoding="utf-8",
        extra="ignore",
    )

    # PostgreSQL
    pg_host: str
    pg_port: int
    pg_db: str
    pg_user: str
    pg_password: str

    # Application
    app_env: str = "development"
    debug: bool = True
    api_host: str
    api_port: int

    # Anthropic Claude API
    anthropic_api_key: str | None = None
    anthropic_model_001: str | None = None

    # OpenAI API (T4 Azazello, embeddings)
    openai_api_key: str | None = None

    # Google Gemini API (T6 Margarita, T7 Yeshua)
    gemini_api_key: str | None = None

    # Cerebras API (T3 Koroviev)
    cerebras_api_key: str | None = None

    @property
    def database_url(self) -> str:
        """Sync database URL for the primary application database."""
        return (
            f"postgresql+psycopg://{self.pg_user}:{self.pg_password}"
            f"@{self.pg_host}:{self.pg_port}/{self.pg_db}"
        )

    @property
    def database_url_async(self) -> str:
        """Async database URL for the primary application database."""
        # Derive async URL from the sync URL to keep the configuration in one place.
        return self.database_url.replace("+psycopg", "+asyncpg")

    @property
    def sdlc_database_url(self) -> str:
        """Sync database URL for SDLC database (agents, sprints, skills)."""
        return f"postgresql+psycopg://{self.pg_user}:{self.pg_password}@{self.pg_host}:{self.pg_port}/sdlc"

    @property
    def auth_database_url(self) -> str:
        """Sync database URL for auth database (users, api_keys)."""
        return f"postgresql+psycopg://{self.pg_user}:{self.pg_password}@{self.pg_host}:{self.pg_port}/app_auth"

    @property
    def orchestration_database_url(self) -> str:
        """Sync database URL for ORCHESTRATION database (engines, pipelines, workflows, orch)."""
        return f"postgresql+psycopg://{self.pg_user}:{self.pg_password}@{self.pg_host}:{self.pg_port}/orchestration"

    @property
    def news_database_url(self) -> str:
        """Sync database URL for NEWS database (pipeline: scrapes, text_blobs, claims)."""
        return f"postgresql+psycopg://{self.pg_user}:{self.pg_password}@{self.pg_host}:{self.pg_port}/news"

    @property
    def cognitive_warfare_database_url(self) -> str:
        """Sync database URL for cognitive_warfare database (cog_exploits, research schemas)."""
        return f"postgresql+psycopg://{self.pg_user}:{self.pg_password}@{self.pg_host}:{self.pg_port}/cognitive_warfare"


@lru_cache
def get_settings() -> Settings:
    """Get cached settings instance."""
    return Settings()

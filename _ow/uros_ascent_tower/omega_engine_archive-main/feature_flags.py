"""
--- yaml
title: feature_flags
file_name: feature_flags.py
file_location: ~/anomalon/anomalon_kernel/agents/integrations/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Feature flags for optional Agents MCP integrations.

All integrations default to disabled to ensure the MCP server works
without optional dependencies.

Environment Variables:
    GRAPHITI_ENABLED: Enable Graphiti knowledge graph integration (default: false)
    GRAPHITI_SYNC_BLOB: Sync BLOB evaluations to Graphiti (default: true when Graphiti enabled)
    GRAPHITI_SYNC_RESULTS: Sync agent results to Graphiti (default: false)
    GRAPHITI_URI: Neo4j connection URI (default: neo4j://127.0.0.1:7687)
    GRAPHITI_USER: Neo4j username (default: neo4j)
    GRAPHITI_PASSWORD: Neo4j password (required when enabled)
    GRAPHITI_GROUP_ID: Graphiti group ID for data partitioning (default: agents-mcp)
    GRAPHITI_LOCAL_ENABLED: Enable local memory fallback (default: false)
    GRAPHITI_LOCAL_PATH: Override default storage path (default: ~/.anomalon/memories)
    GRAPHITI_LOCAL_SYNC_PENDING: Sync pending memories when Neo4j available (default: true)

Sprint 041: STORY-041-003
Sprint 041-0: STORY-041-0-005 (local memory fallback)
"""

import logging
import os
from dataclasses import dataclass, field
from pathlib import Path

logger = logging.getLogger(__name__)


def _parse_bool(value: str | None, default: bool = False) -> bool:
    """Parse a boolean from environment variable string."""
    if value is None:
        return default
    return value.lower() in ("true", "1", "yes", "on", "enabled")


@dataclass
class GraphitiConfig:
    """Configuration for Graphiti integration."""

    enabled: bool = False
    sync_blob: bool = True
    sync_results: bool = False
    uri: str = "neo4j://127.0.0.1:7687"
    user: str = "neo4j"
    password: str = ""
    group_id: str = "agents-mcp"
    # LLM settings for Graphiti
    llm_provider: str = "openai"
    llm_model: str = "gpt-4.1-mini"
    embedder_model: str = "text-embedding-3-small"

    @classmethod
    def from_env(cls) -> "GraphitiConfig":
        """Load configuration from environment variables."""
        enabled = _parse_bool(os.environ.get("GRAPHITI_ENABLED"), default=False)

        return cls(
            enabled=enabled,
            sync_blob=_parse_bool(os.environ.get("GRAPHITI_SYNC_BLOB"), default=True),
            sync_results=_parse_bool(os.environ.get("GRAPHITI_SYNC_RESULTS"), default=False),
            # Support standard NEO4J_ env vars as fallbacks
            uri=os.environ.get("GRAPHITI_URI", os.environ.get("NEO4J_URI", "neo4j://127.0.0.1:7687")),
            user=os.environ.get("GRAPHITI_USER", os.environ.get("NEO4J_USERNAME", os.environ.get("NEO4J_USER", "neo4j"))),
            password=os.environ.get("GRAPHITI_PASSWORD", os.environ.get("NEO4J_PASSWORD", "")),
            group_id=os.environ.get("GRAPHITI_GROUP_ID", "agents-mcp"),
            llm_provider=os.environ.get("GRAPHITI_LLM_PROVIDER", "gemini"), # User Preference: Vertex/Gemini
            llm_model=os.environ.get("GRAPHITI_LLM_MODEL", "gemini-1.5-flash"),
            embedder_model=os.environ.get("GRAPHITI_EMBEDDER_MODEL", "text-embedding-004"),
        )

    def validate(self) -> list[str]:
        """Validate configuration, return list of errors."""
        errors = []
        if self.enabled:
            if not self.password:
                errors.append("GRAPHITI_PASSWORD is required when GRAPHITI_ENABLED=true")
            if not os.environ.get("OPENAI_API_KEY"):
                errors.append("OPENAI_API_KEY is required for Graphiti embeddings")
        return errors


@dataclass
class LocalMemoryConfig:
    """Configuration for local memory storage fallback."""

    enabled: bool = False
    base_path: Path = field(default_factory=lambda: Path.home() / ".anomalon" / "memories")
    sync_pending: bool = True  # Sync to Neo4j when available

    @classmethod
    def from_env(cls) -> "LocalMemoryConfig":
        """Load configuration from environment variables."""
        default_path = Path.home() / ".anomalon" / "memories"
        custom_path = os.environ.get("GRAPHITI_LOCAL_PATH")

        return cls(
            enabled=_parse_bool(os.environ.get("GRAPHITI_LOCAL_ENABLED"), default=False),
            base_path=Path(custom_path) if custom_path else default_path,
            sync_pending=_parse_bool(os.environ.get("GRAPHITI_LOCAL_SYNC_PENDING"), default=True),
        )


@dataclass
class FeatureFlags:
    """Feature flags for Agents MCP Server."""

    graphiti: GraphitiConfig = field(default_factory=GraphitiConfig)
    local_memory: LocalMemoryConfig = field(default_factory=LocalMemoryConfig)

    @classmethod
    def from_env(cls) -> "FeatureFlags":
        """Load all feature flags from environment."""
        return cls(
            graphiti=GraphitiConfig.from_env(),
            local_memory=LocalMemoryConfig.from_env(),
        )

    def log_status(self) -> None:
        """Log the status of all feature flags."""
        logger.info("Feature Flags Status:")
        logger.info(f"  Graphiti Enabled: {self.graphiti.enabled}")
        if self.graphiti.enabled:
            logger.info(f"    - URI: {self.graphiti.uri}")
            logger.info(f"    - Group ID: {self.graphiti.group_id}")
            logger.info(f"    - Sync BLOB: {self.graphiti.sync_blob}")
            logger.info(f"    - Sync Results: {self.graphiti.sync_results}")
        logger.info(f"  Local Memory Enabled: {self.local_memory.enabled}")
        if self.local_memory.enabled:
            logger.info(f"    - Path: {self.local_memory.service_base_path}")
            logger.info(f"    - Sync Pending: {self.local_memory.sync_pending}")

    def validate_all(self) -> list[str]:
        """Validate all configurations, return list of errors."""
        errors = []
        errors.extend(self.graphiti.validate())
        return errors


# Singleton instance
_feature_flags: FeatureFlags | None = None


def get_feature_flags() -> FeatureFlags:
    """Get the singleton FeatureFlags instance."""
    global _feature_flags
    if _feature_flags is None:
        _feature_flags = FeatureFlags.from_env()
    return _feature_flags


def reset_feature_flags() -> None:
    """Reset feature flags (useful for testing)."""
    global _feature_flags
    _feature_flags = None


def is_graphiti_enabled() -> bool:
    """Quick check if Graphiti is enabled."""
    return get_feature_flags().graphiti.enabled

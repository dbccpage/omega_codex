"""
--- yaml
title: local_memory_store
file_name: local_memory_store.py
file_location: ~/anomalon/anomalon_kernel/agents/integrations/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Local memory storage for Graphiti fallback.

Provides JSON-based local storage for agent memories when Neo4j is unavailable.
Pattern inspired by AutoClaude's ~/.auto-claude/memories/ approach.

Storage location: ~/.anomalon/memories/
Structure:
    ~/.anomalon/memories/
        episodes/
            {agent_code}/
                {episode_uuid}.json
        facts/
            {group_id}/
                {fact_uuid}.json
        index.json  # Quick lookup index

Environment Variables:
    GRAPHITI_LOCAL_ENABLED: Enable local memory storage (default: false)
    GRAPHITI_LOCAL_PATH: Override default path (default: ~/.anomalon/memories)
    GRAPHITI_LOCAL_SYNC_PENDING: Sync pending memories to Neo4j when available (default: true)

Sprint 041-0: STORY-041-0-005
"""

import asyncio
import json
import logging
import os
import uuid
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

logger = logging.getLogger(__name__)


def _parse_bool(value: str | None, default: bool = False) -> bool:
    """Parse a boolean from environment variable string."""
    if value is None:
        return default
    return value.lower() in ("true", "1", "yes", "on", "enabled")


@dataclass
class LocalMemoryConfig:
    """Configuration for local memory storage."""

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
class LocalEpisode:
    """A locally stored episode (BLOB evaluation)."""

    uuid: str
    name: str
    episode_body: str
    source: str
    source_description: str
    group_id: str
    reference_time: str  # ISO format
    agent_code: str
    task_code: str
    sprint_id: int
    episode_type: str  # "blob1" or "blob2"
    created_at: str  # ISO format
    synced_to_neo4j: bool = False
    neo4j_uuid: str | None = None

    def to_dict(self) -> dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "LocalEpisode":
        """Create from dictionary."""
        return cls(**data)


@dataclass
class LocalFact:
    """A locally stored fact extracted from episodes."""

    uuid: str
    fact: str
    group_id: str
    source_episode_uuid: str
    created_at: str
    synced_to_neo4j: bool = False

    def to_dict(self) -> dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "LocalFact":
        """Create from dictionary."""
        return cls(**data)


class LocalMemoryStore:
    """Local JSON-based memory storage.

    Thread-safe storage for agent memories when Neo4j is unavailable.
    """

    def __init__(self, config: LocalMemoryConfig | None = None):
        self.config = config or LocalMemoryConfig.from_env()
        self._lock = asyncio.Lock()
        self._index: dict[str, Any] = {}
        self._initialized = False

    async def initialize(self) -> None:
        """Initialize storage directories and load index."""
        if self._initialized:
            return

        async with self._lock:
            if self._initialized:
                return

            # Create directory structure
            base = self.config.service_base_path
            (base / "episodes").mkdir(parents=True, exist_ok=True)
            (base / "facts").mkdir(parents=True, exist_ok=True)

            # Load or create index
            index_path = base / "index.json"
            if index_path.exists():
                try:
                    with open(index_path) as f:
                        self._index = json.load(f)
                    logger.info(f"Loaded local memory index with {len(self._index.get('episodes', []))} episodes")
                except Exception as e:
                    logger.warning(f"Failed to load index, creating new: {e}")
                    self._index = {"episodes": [], "facts": [], "pending_sync": []}
            else:
                self._index = {"episodes": [], "facts": [], "pending_sync": []}
                await self._save_index()

            self._initialized = True
            logger.info(f"Local memory store initialized at {base}")

    async def _save_index(self) -> None:
        """Save the index file."""
        index_path = self.config.service_base_path / "index.json"
        with open(index_path, "w") as f:
            json.dump(self._index, f, indent=2)

    async def add_episode(
        self,
        name: str,
        episode_body: str,
        source: str,
        source_description: str,
        group_id: str,
        agent_code: str,
        task_code: str,
        sprint_id: int,
        episode_type: str,
        reference_time: datetime | None = None,
    ) -> LocalEpisode:
        """Add a new episode to local storage.

        Args:
            name: Episode name
            episode_body: Episode content
            source: Source identifier (e.g., "blob_protocol")
            source_description: Human-readable source description
            group_id: Group for partitioning
            agent_code: Agent that created this episode
            task_code: Task being evaluated
            sprint_id: Sprint number
            episode_type: "blob1" or "blob2"
            reference_time: When the episode occurred

        Returns:
            The created LocalEpisode
        """
        await self.initialize()

        episode_uuid = str(uuid.uuid4())
        now = datetime.now(timezone.utc).isoformat()
        ref_time = (reference_time or datetime.now(timezone.utc)).isoformat()

        episode = LocalEpisode(
            uuid=episode_uuid,
            name=name,
            episode_body=episode_body,
            source=source,
            source_description=source_description,
            group_id=group_id,
            reference_time=ref_time,
            agent_code=agent_code,
            task_code=task_code,
            sprint_id=sprint_id,
            episode_type=episode_type,
            created_at=now,
            synced_to_neo4j=False,
        )

        async with self._lock:
            # Create agent directory
            agent_dir = self.config.service_base_path / "episodes" / agent_code
            agent_dir.mkdir(parents=True, exist_ok=True)

            # Save episode file
            episode_path = agent_dir / f"{episode_uuid}.json"
            with open(episode_path, "w") as f:
                json.dump(episode.to_dict(), f, indent=2)

            # Update index
            self._index["episodes"].append(
                {
                    "uuid": episode_uuid,
                    "agent_code": agent_code,
                    "task_code": task_code,
                    "sprint_id": sprint_id,
                    "episode_type": episode_type,
                    "created_at": now,
                }
            )
            self._index["pending_sync"].append(episode_uuid)
            await self._save_index()

        logger.info(f"Local episode created: {episode_uuid} for {name}")
        return episode

    async def get_episode(self, episode_uuid: str) -> LocalEpisode | None:
        """Get an episode by UUID."""
        await self.initialize()

        # Find episode in index
        for ep_info in self._index.get("episodes", []):
            if ep_info["uuid"] == episode_uuid:
                agent_code = ep_info["agent_code"]
                episode_path = self.config.service_base_path / "episodes" / agent_code / f"{episode_uuid}.json"
                if episode_path.exists():
                    with open(episode_path) as f:
                        return LocalEpisode.from_dict(json.load(f))
        return None

    async def search_episodes(
        self,
        query: str,
        agent_filter: str | None = None,
        sprint_filter: int | None = None,
        limit: int = 10,
    ) -> list[LocalEpisode]:
        """Simple text search over episodes.

        Note: This is a basic implementation. For semantic search,
        use the full Graphiti integration with Neo4j.
        """
        await self.initialize()

        results: list[LocalEpisode] = []
        query_lower = query.lower()

        for ep_info in self._index.get("episodes", []):
            # Apply filters
            if agent_filter and ep_info["agent_code"] != agent_filter:
                continue
            if sprint_filter and ep_info["sprint_id"] != sprint_filter:
                continue

            # Load and search episode
            episode = await self.get_episode(ep_info["uuid"])
            if episode is None:
                continue

            # Simple text matching
            if query_lower in episode.episode_body.lower() or query_lower in episode.name.lower():
                results.append(episode)

            if len(results) >= limit:
                break

        return results

    async def get_agent_history(
        self,
        agent_code: str,
        sprint_filter: int | None = None,
        limit: int = 20,
    ) -> list[LocalEpisode]:
        """Get all episodes for an agent."""
        await self.initialize()

        results: list[LocalEpisode] = []

        for ep_info in self._index.get("episodes", []):
            if ep_info["agent_code"] != agent_code:
                continue
            if sprint_filter and ep_info["sprint_id"] != sprint_filter:
                continue

            episode = await self.get_episode(ep_info["uuid"])
            if episode:
                results.append(episode)

            if len(results) >= limit:
                break

        # Sort by created_at descending (newest first)
        results.sort(key=lambda e: e.created_at, reverse=True)
        return results

    async def get_pending_sync_episodes(self) -> list[LocalEpisode]:
        """Get episodes that haven't been synced to Neo4j."""
        await self.initialize()

        results: list[LocalEpisode] = []
        for episode_uuid in self._index.get("pending_sync", []):
            episode = await self.get_episode(episode_uuid)
            if episode and not episode.synced_to_neo4j:
                results.append(episode)
        return results

    async def mark_synced(self, episode_uuid: str, neo4j_uuid: str) -> None:
        """Mark an episode as synced to Neo4j."""
        await self.initialize()

        episode = await self.get_episode(episode_uuid)
        if episode is None:
            return

        async with self._lock:
            # Update episode file
            episode.synced_to_neo4j = True
            episode.neo4j_uuid = neo4j_uuid

            episode_path = self.config.service_base_path / "episodes" / episode.agent_code / f"{episode_uuid}.json"
            with open(episode_path, "w") as f:
                json.dump(episode.to_dict(), f, indent=2)

            # Remove from pending_sync
            if episode_uuid in self._index["pending_sync"]:
                self._index["pending_sync"].remove(episode_uuid)
                await self._save_index()

        logger.info(f"Episode {episode_uuid} marked as synced to Neo4j ({neo4j_uuid})")

    async def get_stats(self) -> dict[str, Any]:
        """Get storage statistics."""
        await self.initialize()

        episodes = self._index.get("episodes", [])
        pending = self._index.get("pending_sync", [])

        # Count by agent
        agents: dict[str, int] = {}
        for ep in episodes:
            agent = ep.get("agent_code", "unknown")
            agents[agent] = agents.get(agent, 0) + 1

        return {
            "total_episodes": len(episodes),
            "pending_sync": len(pending),
            "agents": agents,
            "storage_path": str(self.config.service_base_path),
        }


# Singleton instance
_local_store: LocalMemoryStore | None = None


def get_local_memory_store() -> LocalMemoryStore:
    """Get the singleton LocalMemoryStore instance."""
    global _local_store
    if _local_store is None:
        _local_store = LocalMemoryStore()
    return _local_store


def is_local_memory_enabled() -> bool:
    """Quick check if local memory storage is enabled."""
    config = LocalMemoryConfig.from_env()
    return config.enabled


async def add_local_episode(
    episode_type: str,
    agent_code: str,
    task_code: str,
    sprint_id: int,
    content: str,
    group_id: str = "agents-mcp",
    reference_time: datetime | None = None,
) -> dict[str, Any]:
    """Add an episode to local storage.

    Convenience function that mirrors add_blob_episode from graphiti_client.
    """
    if not is_local_memory_enabled():
        return {"status": "skipped", "reason": "local_memory_not_enabled"}

    try:
        store = get_local_memory_store()
        episode_name = f"{episode_type.upper()}: {agent_code} on {task_code}"
        source_description = (
            "BLOB Protocol v6.2 Evaluation Start" if episode_type == "blob1" else "BLOB Protocol v6.2 Evaluation End"
        )

        episode = await store.add_episode(
            name=episode_name,
            episode_body=content,
            source="blob_protocol",
            source_description=source_description,
            group_id=group_id,
            agent_code=agent_code,
            task_code=task_code,
            sprint_id=sprint_id,
            episode_type=episode_type,
            reference_time=reference_time,
        )

        return {
            "status": "success",
            "episode_uuid": episode.uuid,
            "episode_name": episode_name,
            "storage": "local",
        }

    except Exception as e:
        logger.error(f"Failed to add local episode: {e}")
        return {"status": "error", "error": str(e)}

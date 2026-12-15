"""
--- yaml
title: graphiti_client
file_name: graphiti_client.py
file_location: ~/anomalon/anomalon_kernel/agents/integrations/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Graphiti client integration for Agents MCP Server.

Provides an async Graphiti client wrapper that can be optionally loaded.
Fails gracefully when graphiti-core is not installed or Neo4j is unavailable.

When Neo4j is unavailable, falls back to local JSON-based storage if enabled.
Local storage path: ~/.anomalon/memories/

Usage:
    from integrations.graphiti_client import get_graphiti_client, is_graphiti_available

    if is_graphiti_available():
        client = await get_graphiti_client()
        await client.add_episode(...)

Sprint 041: STORY-041-001
Sprint 041-0: STORY-041-0-005 (local fallback)
"""

import asyncio
import logging
import os
from datetime import datetime, timezone
from typing import Any

from .feature_flags import get_feature_flags, is_graphiti_enabled
from .local_memory_store import add_local_episode, is_local_memory_enabled

logger = logging.getLogger(__name__)

# Lazy import flag - graphiti-core is heavy, only import when needed
_graphiti_imported = False
_import_error: str | None = None

# Graphiti client singleton
_graphiti_client: Any = None
_client_lock = asyncio.Lock()


def _try_import_graphiti() -> bool:
    """Attempt to import graphiti-core, return success status."""
    global _graphiti_imported, _import_error

    if _graphiti_imported:
        # If we've already attempted import, success is implied if no import error was recorded.
        return _import_error is None

    _graphiti_imported = True

    try:
        # These imports are heavy (torch, transformers, etc.)
        from graphiti_core import Graphiti  # noqa: F401
        from graphiti_core.embedder import OpenAIEmbedder  # noqa: F401
        from graphiti_core.llm_client import OpenAIClient  # noqa: F401

        logger.info("graphiti-core imported successfully")
        return True

    except ImportError as e:
        _import_error = str(e)
        logger.warning(f"graphiti-core not available: {e}")
        return False


def is_graphiti_available() -> bool:
    """Check if Graphiti is both enabled and available."""
    if not is_graphiti_enabled():
        return False
    return _try_import_graphiti()


async def get_graphiti_client() -> Any:
    """Get or create the Graphiti client singleton.

    Returns:
        Graphiti client instance, or None if not available.

    Raises:
        RuntimeError: If Graphiti is enabled but configuration is invalid.
    """
    global _graphiti_client

    if not is_graphiti_available():
        return None

    async with _client_lock:
        if _graphiti_client is not None:
            return _graphiti_client

        config = get_feature_flags().graphiti

        # Validate configuration
        errors = config.validate()
        if errors:
            raise RuntimeError(f"Graphiti configuration errors: {', '.join(errors)}")

        # Import Graphiti components
        from graphiti_core import Graphiti
        from graphiti_core.embedder import OpenAIEmbedder
        from graphiti_core.embedder.openai import OpenAIEmbedderConfig
        from graphiti_core.llm_client import OpenAIClient
        from graphiti_core.llm_client.config import LLMConfig

        # Get API key
        openai_api_key = os.environ.get("OPENAI_API_KEY", "")

        # Configure LLM/Embedder based on provider
        if config.llm_provider == "gemini":
            logger.info("Configuring Graphiti for Vertex AI / Gemini")
            # Lazy import Gemini classes
            from graphiti_core.embedder.gemini import GeminiEmbedder, GeminiEmbedderConfig
            from graphiti_core.llm_client.gemini_client import GeminiClient

            api_key = os.environ.get("GOOGLE_API_KEY", os.environ.get("VERTEX_API_KEY", ""))

            # Gemini Client
            llm_config = LLMConfig(
                api_key=api_key,
                model=config.llm_model,     # e.g. "gemini-1.5-flash"
                small_model=config.llm_model,
            )
            llm_client = GeminiClient(config=llm_config)

            # Gemini Embedder
            embedder_config = GeminiEmbedderConfig(
                api_key=api_key,
                embedding_model=config.embedder_model # e.g. "text-embedding-004"
            )
            embedder = GeminiEmbedder(config=embedder_config)

        elif config.llm_provider == "ollama":
            logger.info("Configuring Graphiti for Sovereign Mode (Ollama)")
            base_url = os.environ.get("OLLAMA_BASE_URL", "http://localhost:11434/v1")
            dummy_key = "ollama"

            # Sovereign LLM (OpenAI Compatible)
            llm_config = LLMConfig(
                api_key=dummy_key,
                model=config.llm_model,
                small_model=config.llm_model,
                base_url=base_url
            )
            llm_client = OpenAIClient(config=llm_config)

            # Sovereign Embedder (OpenAI Compatible)
            embedder_config = OpenAIEmbedderConfig(
                api_key=dummy_key,
                base_url=base_url,
                embedding_model=config.embedder_model
            )
            embedder = OpenAIEmbedder(config=embedder_config)

        else:
            # Standard OpenAI
            llm_config = LLMConfig(
                api_key=openai_api_key,
                model=config.llm_model,
                small_model=config.llm_model,
            )
            llm_client = OpenAIClient(config=llm_config)

            embedder_config = OpenAIEmbedderConfig(
                api_key=openai_api_key,
                embedding_model=config.embedder_model,
            )
            embedder = OpenAIEmbedder(config=embedder_config)

        # Create Graphiti client
        logger.info(f"Connecting to Graphiti at {config.uri}...")
        _graphiti_client = Graphiti(
            uri=config.uri,
            user=config.user,
            password=config.password,
            llm_client=llm_client,
            embedder=embedder,
        )

        # Build indices (idempotent)
        try:
            await _graphiti_client.build_indices()
            logger.info("Graphiti indices ready")
        except Exception as e:
            logger.warning(f"Failed to build Graphiti indices: {e}")

        return _graphiti_client


async def close_graphiti_client() -> None:
    """Close the Graphiti client connection."""
    global _graphiti_client

    async with _client_lock:
        if _graphiti_client is not None:
            try:
                await _graphiti_client.close()
                logger.info("Graphiti client closed")
            except Exception as e:
                logger.warning(f"Error closing Graphiti client: {e}")
            finally:
                _graphiti_client = None


async def add_blob_episode(
    episode_type: str,  # "blob1" or "blob2"
    agent_code: str,
    task_code: str,
    sprint_id: int,
    content: str,
    reference_time: datetime | None = None,
) -> dict[str, Any]:
    """Add a BLOB evaluation episode to Graphiti or local storage.

    This is a fire-and-forget operation - failures are logged but don't
    propagate to the caller.

    Fallback behavior:
    1. If Graphiti available and sync_blob enabled → write to Neo4j
    2. If Graphiti unavailable but local_memory enabled → write to local JSON
    3. Otherwise → skip with reason

    Args:
        episode_type: "blob1" for evaluation start, "blob2" for evaluation end
        agent_code: The agent that submitted the evaluation
        task_code: The task being evaluated
        sprint_id: The sprint ID
        content: The episode content (narrative text)
        reference_time: When the evaluation occurred (default: now)

    Returns:
        dict with status and episode_uuid if successful
    """
    config = get_feature_flags()

    # Try Graphiti first if enabled
    if is_graphiti_available() and config.graphiti.sync_blob:
        try:
            client = await get_graphiti_client()
            if client is not None:
                episode_name = f"{episode_type.upper()}: {agent_code} on {task_code}"
                source_description = (
                    "BLOB Protocol v6.2 Evaluation Start"
                    if episode_type == "blob1"
                    else "BLOB Protocol v6.2 Evaluation End"
                )

                result = await client.add_episode(
                    name=episode_name,
                    episode_body=content,
                    source="blob_protocol",
                    source_description=source_description,
                    group_id=config.graphiti.group_id,
                    reference_time=reference_time or datetime.now(timezone.utc),
                )

                episode_uuid = getattr(result, "uuid", None) or "unknown"
                logger.info(f"Graphiti episode created: {episode_uuid} for {episode_name}")

                return {
                    "status": "success",
                    "episode_uuid": episode_uuid,
                    "episode_name": episode_name,
                    "storage": "neo4j",
                }

        except Exception as e:
            logger.warning(f"Graphiti write failed, checking local fallback: {e}")
            # Fall through to local storage

    # Fallback to local storage if enabled
    if is_local_memory_enabled():
        logger.info(f"Using local memory storage for {episode_type} episode")
        return await add_local_episode(
            episode_type=episode_type,
            agent_code=agent_code,
            task_code=task_code,
            sprint_id=sprint_id,
            content=content,
            group_id=config.graphiti.group_id,
            reference_time=reference_time,
        )

    # Neither storage available
    reason = "graphiti_and_local_disabled"
    if is_graphiti_enabled():
        reason = "graphiti_sync_blob_disabled_and_local_disabled"
    elif is_local_memory_enabled():
        reason = "should_not_reach_here"  # Logic error

    return {"status": "skipped", "reason": reason}


def format_blob1_episode(
    agent_code: str,
    task_code: str,
    sprint_id: int,
    predictions: dict[str, Any],
    hfd_state: dict[str, Any] | None = None,
) -> str:
    """Format BLOB1 data as episode content.

    Args:
        agent_code: Agent identifier
        task_code: Task identifier
        sprint_id: Sprint number
        predictions: Predictions dict with p_success, estimated_duration_minutes
        hfd_state: Optional HFD state dict

    Returns:
        Formatted episode content string
    """
    p_success = predictions.get("p_success", 0.5)
    duration = predictions.get("estimated_duration_minutes", "unknown")

    content = f"""Agent {agent_code} started evaluation for task {task_code} in Sprint {sprint_id}.

Predictions:
- Success probability: {p_success * 100:.0f}%
- Estimated duration: {duration} minutes"""

    if hfd_state:
        content += f"""

HFD State:
- Hunger: {hfd_state.get("hunger", "unspecified")}
- Fear: {hfd_state.get("fear", "unspecified")}
- Desire: {hfd_state.get("desire", "unspecified")}"""

    content += "\n\nThis is a BLOB Protocol v6.2 evaluation start record."
    return content


def format_blob2_episode(
    agent_code: str,
    task_code: str,
    sprint_id: int,
    predictions: dict[str, Any],
    actuals: dict[str, Any],
    outcome: dict[str, Any],
    brier_score: float,
) -> str:
    """Format BLOB2 data as episode content.

    Args:
        agent_code: Agent identifier
        task_code: Task identifier
        sprint_id: Sprint number
        predictions: Original predictions (from BLOB1)
        actuals: Actual outcome dict with 'actual' key (0 or 1)
        outcome: Outcome metadata with status, duration_minutes, etc.
        brier_score: Computed Brier score

    Returns:
        Formatted episode content string
    """
    p_success = predictions.get("p_success", 0.5)
    actual = actuals.get("actual", 0)
    status = outcome.get("status", "unknown")
    duration = outcome.get("duration_minutes", "unknown")
    estimated = predictions.get("estimated_duration_minutes", "unknown")

    # Calibration assessment
    if actual == 1:
        if p_success >= 0.8:
            calibration = "well-calibrated, confident and correct"
        elif p_success >= 0.5:
            calibration = "underconfident, succeeded despite moderate prediction"
        else:
            calibration = "significantly underconfident"
    else:
        if p_success <= 0.2:
            calibration = "well-calibrated, pessimistic and correct"
        elif p_success <= 0.5:
            calibration = "slightly overconfident"
        else:
            calibration = "significantly overconfident, failed despite high prediction"

    content = f"""Agent {agent_code} completed task {task_code} in Sprint {sprint_id}.

Outcome:
- Status: {status}
- Actual result: {"success" if actual == 1 else "failure"}
- Duration: {duration} minutes (estimated: {estimated})

Calibration:
- Predicted: {p_success * 100:.0f}% success
- Actual: {"success" if actual == 1 else "failure"}
- Brier Score: {brier_score:.4f}
- Assessment: {calibration}"""

    notes = outcome.get("notes")
    if notes:
        content += f"\n\nNotes: {notes}"

    content += "\n\nThis is a BLOB Protocol v6.2 evaluation end record."
    return content

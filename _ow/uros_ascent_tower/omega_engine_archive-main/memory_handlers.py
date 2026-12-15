"""
--- yaml
title: memory_handlers
file_name: memory_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Memory Layer Handlers.

CONFUCIUS SDK - Sprint 036: Session memory and note-taking for self-improving agents.

Provides MCP tools for:
- take_note: Save insights during sessions
- recall_notes: Search session memory
- get_session_context: Retrieve handoff context
- save_learning: Extract reusable learnings
- get_agent_calibration: Query historical Brier scores

Memory Storage:
- Default: ~/.claude/memory/
- Custom: Set CONFUCIUS_MEMORY_DIR environment variable
  Example: CONFUCIUS_MEMORY_DIR=anomalon/0_memories for Obsidian integration

Configuration (Sprint 071):
- Environment variable: CONFUCIUS_MEMORY_DIR
- Constructor parameter: memory_dir
"""

import json
import logging
import os
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from uuid import uuid4

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..errors import database_unavailable_error, error_response, internal_error, required_field_error

logger = logging.getLogger(__name__)


def _get_default_memory_dir() -> Path:
    """Get the memory directory from environment or use default.

    Supports CONFUCIUS_MEMORY_DIR environment variable for custom locations
    (e.g., Obsidian-accessible directories).

    Returns:
        Path to memory directory
    """
    env_dir = os.environ.get("CONFUCIUS_MEMORY_DIR")
    if env_dir:
        return Path(env_dir)
    return Path.home() / ".claude" / "memory"


# Default memory directory (supports CONFUCIUS_MEMORY_DIR env var)
DEFAULT_MEMORY_DIR = _get_default_memory_dir()


class MemoryStore:
    """
    Manages session memory using markdown files.

    Directory Structure:
        ~/.claude/memory/
        ├── sessions/           # Per-session notes (session_id.md)
        ├── learnings/          # Extracted learnings (YYYY-MM-DD_topic.md)
        ├── decisions/          # Architecture decisions
        ├── context/            # Handoff summaries
        └── index.json          # Quick lookup index
    """

    def __init__(self, memory_dir: Path | None = None):
        """Initialize memory store.

        Args:
            memory_dir: Base directory for memory files. Defaults to ~/.claude/memory/
        """
        self.memory_dir = memory_dir or DEFAULT_MEMORY_DIR
        self._ensure_directories()

    def _ensure_directories(self) -> None:
        """Create memory directory structure if it doesn't exist."""
        for subdir in ["sessions", "learnings", "decisions", "context"]:
            (self.memory_dir / subdir).mkdir(parents=True, exist_ok=True)

        # Create index if not exists
        index_path = self.memory_dir / "index.json"
        if not index_path.exists():
            self._save_index({"notes": [], "learnings": [], "sessions": []})

    def _load_index(self) -> dict:
        """Load the memory index."""
        index_path = self.memory_dir / "index.json"
        try:
            with open(index_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except (json.JSONDecodeError, FileNotFoundError):
            return {"notes": [], "learnings": [], "sessions": []}

    def _save_index(self, index: dict) -> None:
        """Save the memory index atomically."""
        index_path = self.memory_dir / "index.json"
        temp_path = index_path.with_suffix(".tmp")
        with open(temp_path, "w", encoding="utf-8") as f:
            json.dump(index, f, indent=2)
        temp_path.replace(index_path)

    def take_note(
        self,
        content: str,
        note_type: str = "insight",
        tags: list[str] | None = None,
        session_id: str | None = None,
    ) -> dict:
        """Save a note to session memory.

        Args:
            content: Note content (supports markdown)
            note_type: Type of note (insight, decision, followup, learning)
            tags: Optional tags for searchability
            session_id: Optional session identifier

        Returns:
            dict with note_id and file path
        """
        note_id = str(uuid4())[:8]
        timestamp = datetime.now(timezone.utc)
        date_str = timestamp.strftime("%Y-%m-%d")
        time_str = timestamp.strftime("%H:%M:%S")

        # Determine session file
        session_id = session_id or date_str
        session_file = self.memory_dir / "sessions" / f"{session_id}.md"

        # Build note entry
        tags_str = ", ".join(tags) if tags else ""
        note_entry = f"""
## [{note_type.upper()}] {time_str} (#{note_id})
{f"**Tags**: {tags_str}" if tags_str else ""}

{content}

---
"""

        # Append to session file
        if session_file.exists():
            with open(session_file, "a", encoding="utf-8") as f:
                f.write(note_entry)
        else:
            # Create new session file with header
            header = f"""# Session Notes: {session_id}

**Created**: {timestamp.isoformat()}

---
"""
            with open(session_file, "w", encoding="utf-8") as f:
                f.write(header + note_entry)

        # Update index
        index = self._load_index()
        index["notes"].append(
            {
                "note_id": note_id,
                "session_id": session_id,
                "note_type": note_type,
                "tags": tags or [],
                "timestamp": timestamp.isoformat(),
                "preview": content[:100] + "..." if len(content) > 100 else content,
            }
        )

        # Keep index manageable (last 1000 notes)
        index["notes"] = index["notes"][-1000:]
        self._save_index(index)

        logger.info(f"Note saved: #{note_id} to {session_file}")

        return {
            "note_id": note_id,
            "session_id": session_id,
            "file": str(session_file),
            "timestamp": timestamp.isoformat(),
        }

    def recall_notes(
        self,
        query: str | None = None,
        tags: list[str] | None = None,
        note_type: str | None = None,
        session_id: str | None = None,
        limit: int = 10,
    ) -> list[dict]:
        """Search session memory.

        Args:
            query: Text search in note content
            tags: Filter by tags
            note_type: Filter by note type
            session_id: Filter by session
            limit: Maximum results

        Returns:
            List of matching notes with metadata
        """
        index = self._load_index()
        results = []

        for note in reversed(index["notes"]):  # Most recent first
            # Apply filters
            if session_id and note.get("session_id") != session_id:
                continue
            if note_type and note.get("note_type") != note_type:
                continue
            if tags:
                note_tags = set(note.get("tags", []))
                if not note_tags.intersection(set(tags)):
                    continue
            if query:
                preview = note.get("preview", "").lower()
                if query.lower() not in preview:
                    continue

            results.append(note)
            if len(results) >= limit:
                break

        return results

    def get_session_context(self, session_id: str | None = None) -> dict:
        """Get context for a session (for handoffs).

        Args:
            session_id: Session to get context for. If None, returns latest.

        Returns:
            dict with session notes, decisions, and followups
        """
        session_file: Path | None
        if session_id:
            session_file = self.memory_dir / "sessions" / f"{session_id}.md"
        else:
            # Find most recent session file
            session_files = sorted(
                (self.memory_dir / "sessions").glob("*.md"),
                key=lambda p: p.stat().st_mtime,
                reverse=True,
            )
            session_file = session_files[0] if session_files else None

        if not session_file or not session_file.exists():
            return {
                "session_id": session_id,
                "content": None,
                "notes_count": 0,
            }

        with open(session_file, "r", encoding="utf-8") as f:
            content = f.read()

        # Count notes by type
        index = self._load_index()
        session_notes = [n for n in index["notes"] if n.get("session_id") == session_file.stem]

        return {
            "session_id": session_file.stem,
            "content": content,
            "notes_count": len(session_notes),
            "note_types": {
                "insight": len([n for n in session_notes if n.get("note_type") == "insight"]),
                "decision": len([n for n in session_notes if n.get("note_type") == "decision"]),
                "followup": len([n for n in session_notes if n.get("note_type") == "followup"]),
                "learning": len([n for n in session_notes if n.get("note_type") == "learning"]),
            },
            "file": str(session_file),
        }

    def save_learning(
        self,
        title: str,
        content: str,
        source_session: str | None = None,
        tags: list[str] | None = None,
    ) -> dict:
        """Extract and save a reusable learning.

        Args:
            title: Short title for the learning
            content: Full learning content
            source_session: Session where learning originated
            tags: Tags for categorization

        Returns:
            dict with learning_id and file path
        """
        learning_id = str(uuid4())[:8]
        timestamp = datetime.now(timezone.utc)
        date_str = timestamp.strftime("%Y-%m-%d")

        # Create learning file
        slug = title.lower().replace(" ", "_")[:30]
        learning_file = self.memory_dir / "learnings" / f"{date_str}_{slug}.md"

        tags_str = ", ".join(tags) if tags else ""
        learning_content = f"""# {title}

**ID**: {learning_id}
**Date**: {timestamp.isoformat()}
**Source Session**: {source_session or "unknown"}
{f"**Tags**: {tags_str}" if tags_str else ""}

---

{content}
"""

        with open(learning_file, "w", encoding="utf-8") as f:
            f.write(learning_content)

        # Update index
        index = self._load_index()
        index["learnings"].append(
            {
                "learning_id": learning_id,
                "title": title,
                "tags": tags or [],
                "source_session": source_session,
                "timestamp": timestamp.isoformat(),
                "file": str(learning_file),
            }
        )
        self._save_index(index)

        logger.info(f"Learning saved: {title} (#{learning_id})")

        return {
            "learning_id": learning_id,
            "title": title,
            "file": str(learning_file),
            "timestamp": timestamp.isoformat(),
        }

    def list_sessions(self, limit: int = 10) -> list[dict]:
        """List recent sessions.

        Args:
            limit: Maximum sessions to return

        Returns:
            List of session metadata
        """
        session_files = sorted(
            (self.memory_dir / "sessions").glob("*.md"),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )[:limit]

        sessions = []
        for sf in session_files:
            stat = sf.stat()
            sessions.append(
                {
                    "session_id": sf.stem,
                    "file": str(sf),
                    "modified": datetime.fromtimestamp(stat.st_mtime, tz=timezone.utc).isoformat(),
                    "size_bytes": stat.st_size,
                }
            )

        return sessions


# Global memory store instance
_memory_store: MemoryStore | None = None


def get_memory_store() -> MemoryStore:
    """Get the global MemoryStore instance."""
    global _memory_store
    if _memory_store is None:
        _memory_store = MemoryStore()
    return _memory_store


# =============================================================================
# MCP Tool Handlers
# =============================================================================


def _take_note_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for take_note, returning a Result."""
    content = arguments.get("content")
    if not content:
        return Err("content is required")

    note_type = arguments.get("note_type", "insight")
    tags = arguments.get("tags", [])
    session_id = arguments.get("session_id")

    try:
        result = get_memory_store().take_note(
            content=content,
            note_type=note_type,
            tags=tags,
            session_id=session_id,
        )
        return Ok(result)
    except Exception as e:
        logger.exception("Failed to save note")
        return Err(f"Failed to save note: {e}")


async def handle_take_note(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle take_note tool call."""
    result = _take_note_logic(arguments)
    if isinstance(result, Ok):
        data = result.value
        note_type = arguments.get("note_type", "insight")
        return [
            TextContent(
                type="text",
                text=(
                    f"Note saved!\n"
                    f"  ID: #{data['note_id']}\n"
                    f"  Type: {note_type}\n"
                    f"  Session: {data['session_id']}\n"
                    f"  File: {data['file']}"
                ),
            )
        ]
    if result.error == "content is required":
        return error_response(required_field_error("content"))
    return error_response(internal_error(result.error))


def _recall_notes_logic(arguments: dict[str, Any]) -> Result[list, str]:
    """Core logic for recall_notes, returning a Result."""
    query = arguments.get("query")
    tags = arguments.get("tags", [])
    note_type = arguments.get("note_type")
    session_id = arguments.get("session_id")
    limit = arguments.get("limit", 10)

    try:
        results = get_memory_store().recall_notes(
            query=query,
            tags=tags,
            note_type=note_type,
            session_id=session_id,
            limit=limit,
        )
        return Ok(results)
    except Exception as e:
        logger.exception("Failed to recall notes")
        return Err(f"Failed to recall notes: {e}")


async def handle_recall_notes(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle recall_notes tool call."""
    result = _recall_notes_logic(arguments)
    if isinstance(result, Ok):
        results = result.value
        if not results:
            return [TextContent(type="text", text="No matching notes found.")]

        output_lines = [f"Found {len(results)} note(s):\n"]
        for note in results:
            tags_str = ", ".join(note.get("tags", [])) if note.get("tags") else "none"
            output_lines.append(
                f"- [{note['note_type'].upper()}] #{note['note_id']} "
                f"({note['session_id']})\n"
                f"  Tags: {tags_str}\n"
                f"  Preview: {note['preview']}\n"
            )

        return [TextContent(type="text", text="\n".join(output_lines))]
    return error_response(internal_error(result.error))


def _get_session_context_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for get_session_context, returning a Result."""
    session_id = arguments.get("session_id")

    try:
        context = get_memory_store().get_session_context(session_id=session_id)
        return Ok(context)
    except Exception as e:
        logger.exception("Failed to get session context")
        return Err(f"Failed to get session context: {e}")


async def handle_get_session_context(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_session_context tool call."""
    result = _get_session_context_logic(arguments)
    if isinstance(result, Ok):
        data = result.value
        session_id = arguments.get("session_id")

        if not data.get("content"):
            return [
                TextContent(
                    type="text",
                    text=f"No context found for session: {session_id or 'latest'}",
                )
            ]

        note_types = data.get("note_types", {})
        summary = (
            f"Session: {data['session_id']}\n"
            f"Notes: {data['notes_count']} total "
            f"({note_types.get('insight', 0)} insights, "
            f"{note_types.get('decision', 0)} decisions, "
            f"{note_types.get('followup', 0)} followups, "
            f"{note_types.get('learning', 0)} learnings)\n"
            f"File: {data['file']}\n\n"
            f"---\n\n"
            f"{data['content']}"
        )

        return [TextContent(type="text", text=summary)]
    return error_response(internal_error(result.error))


def _save_learning_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for save_learning, returning a Result."""
    title = arguments.get("title")
    content = arguments.get("content")

    if not title or not content:
        return Err("title and content are required")

    source_session = arguments.get("source_session")
    tags = arguments.get("tags", [])

    try:
        learning = get_memory_store().save_learning(
            title=title,
            content=content,
            source_session=source_session,
            tags=tags,
        )
        return Ok(learning)
    except Exception as e:
        logger.exception("Failed to save learning")
        return Err(f"Failed to save learning: {e}")


async def handle_save_learning(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle save_learning tool call."""
    result = _save_learning_logic(arguments)
    if isinstance(result, Ok):
        data = result.value
        return [
            TextContent(
                type="text",
                text=(
                    f"Learning saved!\n  ID: #{data['learning_id']}\n  Title: {data['title']}\n  File: {data['file']}"
                ),
            )
        ]
    if "required" in result.error:
        return error_response(required_field_error("title and content"))
    return error_response(internal_error(result.error))


def _list_sessions_logic(arguments: dict[str, Any]) -> Result[list, str]:
    """Core logic for list_sessions, returning a Result."""
    limit = arguments.get("limit", 10)

    try:
        sessions = get_memory_store().list_sessions(limit=limit)
        return Ok(sessions)
    except Exception as e:
        logger.exception("Failed to list sessions")
        return Err(f"Failed to list sessions: {e}")


async def handle_list_sessions(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle list_sessions tool call."""
    result = _list_sessions_logic(arguments)
    if isinstance(result, Ok):
        sessions = result.value
        if not sessions:
            return [TextContent(type="text", text="No sessions found in memory.")]

        output_lines = [f"Recent sessions ({len(sessions)}):\n"]
        for session in sessions:
            output_lines.append(
                f"- {session['session_id']}\n  Modified: {session['modified']}\n  Size: {session['size_bytes']} bytes\n"
            )

        return [TextContent(type="text", text="\n".join(output_lines))]
    return error_response(internal_error(result.error))


def _get_agent_calibration_logic(arguments: dict[str, Any]) -> Result[str, str]:
    """Core logic for get_agent_calibration, returning a Result."""
    agent_code = arguments.get("agent_code")
    if not agent_code:
        return Err("agent_code is required")

    lookback_days = arguments.get("lookback_days", 30)

    try:
        from ..database import get_db_connection, is_database_available

        if not is_database_available():
            return Err("Database unavailable")

        conn = get_db_connection()
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT
                    COUNT(*) as total_evals,
                    AVG(brier_score) as avg_brier,
                    MIN(brier_score) as best_brier,
                    MAX(brier_score) as worst_brier,
                    STDDEV(brier_score) as stddev_brier,
                    COUNT(CASE WHEN brier_score < 0.25 THEN 1 END) as good_predictions,
                    COUNT(CASE WHEN brier_score >= 0.25 THEN 1 END) as poor_predictions
                FROM agents.evaluations_sprints
                WHERE agent_code = %s
                  AND phase = 'end'
                  AND brier_score IS NOT NULL
                  AND created_at > NOW() - INTERVAL '%s days'
                """,
                (agent_code, lookback_days),
            )

            row = cur.fetchone()
            if not row or row[0] == 0:
                conn.close()
                return Ok(f"No calibration data found for agent '{agent_code}' in last {lookback_days} days")

            total, avg_brier, best, worst, stddev, good, poor = row

            cur.execute(
                """
                SELECT
                    AVG(CASE WHEN created_at > NOW() - INTERVAL '7 days' THEN brier_score END) as recent_avg,
                    AVG(CASE WHEN created_at <= NOW() - INTERVAL '7 days'
                             AND created_at > NOW() - INTERVAL '14 days' THEN brier_score END) as prev_avg
                FROM agents.evaluations_sprints
                WHERE agent_code = %s
                  AND phase = 'end'
                  AND brier_score IS NOT NULL
                  AND created_at > NOW() - INTERVAL '14 days'
                """,
                (agent_code,),
            )
            trend_row = cur.fetchone()

            conn.close()

            trend = "stable"
            if trend_row and trend_row[0] is not None and trend_row[1] is not None:
                recent, prev = float(trend_row[0]), float(trend_row[1])
                if recent < prev - 0.02:
                    trend = "improving"
                elif recent > prev + 0.02:
                    trend = "degrading"

            if avg_brier < 0.10:
                quality = "EXCELLENT"
            elif avg_brier < 0.20:
                quality = "GOOD"
            elif avg_brier < 0.30:
                quality = "FAIR"
            else:
                quality = "NEEDS IMPROVEMENT"

            output = (
                f"Calibration Report: {agent_code}\n"
                f"   Period: Last {lookback_days} days\n\n"
                f"   Total Evaluations: {total}\n"
                f"   Average Brier Score: {float(avg_brier):.4f} ({quality})\n"
                f"   Best Score: {float(best):.4f}\n"
                f"   Worst Score: {float(worst):.4f}\n"
                f"   Std Dev: {float(stddev):.4f}\n"
                f"   Good Predictions (<0.25): {good} ({100 * good // total}%)\n"
                f"   Poor Predictions (>=0.25): {poor} ({100 * poor // total}%)\n"
                f"   Trend: {trend}\n\n"
            )

            if avg_brier > 0.25:
                output += (
                    "Recommendation: Predictions are often overconfident. "
                    "Consider more conservative probability estimates.\n"
                )
            elif stddev and float(stddev) > 0.15:
                output += (
                    "Recommendation: High variance in predictions. Consider more consistent estimation approach.\n"
                )
            else:
                output += "Calibration is healthy. Keep up the good work!\n"

            return Ok(output)

    except Exception as e:
        logger.exception("Failed to get agent calibration")
        return Err(f"Failed to get agent calibration: {e}")


async def handle_get_agent_calibration(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_agent_calibration tool call."""
    result = _get_agent_calibration_logic(arguments)
    if isinstance(result, Ok):
        return [TextContent(type="text", text=result.value)]
    if result.error == "agent_code is required":
        return error_response(required_field_error("agent_code"))
    if result.error == "Database unavailable":
        return error_response(database_unavailable_error())
    return error_response(internal_error(result.error))

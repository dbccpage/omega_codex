"""
--- yaml
title: template_injection
file_name: template_injection.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Database-based template injection for agent prompts.

GAT v7.0: This module provides the injection system for BLOB protocol templates
and other shared content that agents need at spawn time.

The templates are stored in agents.evaluation_metrics_templates and are fetched
at agent spawn time to ensure agents always use the latest schema.

STORY-023-007: Created database-based injection system to replace filesystem injection.
"""

import json
import logging
from functools import lru_cache
from typing import Any

from .database import db_cursor, is_database_available

logger = logging.getLogger(__name__)


# Cache TTL in seconds (5 minutes)
_CACHE_TTL_SECONDS = 300


def _get_latest_template(
    template_name: str,
    version_prefix: str = "v",
) -> dict[str, Any] | None:
    """Fetch the latest version of a template from the database.

    Args:
        template_name: Name of the template (e.g., "Agent Self-Evaluation at Activation")
        version_prefix: Version string prefix (default "v")

    Returns:
        Template JSON dict, or None if not found.
    """
    if not is_database_available():
        logger.warning("Database unavailable for template fetch: %s", template_name)
        return None

    try:
        with db_cursor() as cur:
            # Get the latest version by sorting version strings descending
            # Assumes versions like "v5.3", "v6.1", etc.
            cur.execute(
                """
                SELECT eval_metrics_template_json
                FROM agents.evaluation_metrics_templates
                WHERE eval_metrics_template_name = %s
                ORDER BY eval_metrics_template_version DESC
                LIMIT 1
                """,
                (template_name,),
            )
            row = cur.fetchone()
            if row:
                template_json = row[0]
                # Handle both string and dict returns from psycopg
                if isinstance(template_json, str):
                    return json.loads(template_json)
                return template_json
            return None
    except Exception as e:
        logger.error("Failed to fetch template '%s': %s", template_name, e)
        return None


@lru_cache(maxsize=10)
def get_blob1_template() -> dict[str, Any] | None:
    """Get the latest BLOB1 (activation) template schema.

    Returns:
        Template JSON schema for agent activation evaluations.
    """
    return _get_latest_template("Agent Self-Evaluation at Activation")


@lru_cache(maxsize=10)
def get_blob2_template() -> dict[str, Any] | None:
    """Get the latest BLOB2 (deactivation) template schema.

    Returns:
        Template JSON schema for agent deactivation evaluations.
    """
    return _get_latest_template("Agent Self-Evaluation at Deactivation")


def clear_template_cache() -> None:
    """Clear the template cache.

    Call this when templates are updated in the database.
    """
    get_blob1_template.cache_clear()
    get_blob2_template.cache_clear()
    logger.debug("Template cache cleared")


def format_blob_protocol_for_injection(
    blob1_template: dict[str, Any] | None = None,
    blob2_template: dict[str, Any] | None = None,
) -> str:
    """Format BLOB protocol documentation for agent prompt injection.

    Creates a human-readable summary of the BLOB protocol that includes
    the required fields from the database templates.

    Args:
        blob1_template: Optional pre-fetched BLOB1 template
        blob2_template: Optional pre-fetched BLOB2 template

    Returns:
        Markdown-formatted BLOB protocol section for agent prompts.
    """
    if blob1_template is None:
        blob1_template = get_blob1_template()
    if blob2_template is None:
        blob2_template = get_blob2_template()

    # Extract version info
    blob1_version = blob1_template.get("version", "unknown") if blob1_template else "N/A"
    blob2_version = blob2_template.get("version", "unknown") if blob2_template else "N/A"

    # Extract required agent_claims fields from BLOB1
    blob1_required = []
    if blob1_template:
        agent_claims = blob1_template.get("properties", {}).get("agent_claims", {})
        blob1_required = agent_claims.get("required", [])

    # Extract required agent_claims fields from BLOB2
    blob2_required = []
    if blob2_template:
        agent_claims = blob2_template.get("properties", {}).get("agent_claims", {})
        blob2_required = agent_claims.get("required", [])

    # Build the protocol documentation
    lines = [
        "### BLOB Protocol (Database-Injected)",
        "",
        f"**Schema Version**: BLOB1={blob1_version}, BLOB2={blob2_version}",
        "",
        "**Two-Row Invariant**: Every agent run writes exactly 2 rows (START + END).",
        "",
        "#### BLOB1 - Spawn (Before Work)",
        "",
        "```python",
        "mcp__agents__submit_evaluation_start(",
        '    start_client_request_id="<UUID>",  # Idempotency key',
        "    sprint_id=<int>,",
        '    agent_code="<agent_name>",',
        '    task_code="<SPRINT-XXX-TASK-Y>",',
        '    predictions={"p_success": <0.0-1.0>}',
        ")",
        "# Returns: evaluation_id (save for BLOB2)",
        "```",
        "",
    ]

    if blob1_required:
        lines.extend(
            [
                "**Required agent_claims fields:**",
                "",
            ]
        )
        for field in blob1_required:
            lines.append(f"- `{field}`")
        lines.append("")

    lines.extend(
        [
            "#### BLOB2 - Despawn (After Work)",
            "",
            "```python",
            "mcp__agents__submit_evaluation_end(",
            '    end_client_request_id="<UUID>",',
            '    start_client_request_id="<from_blob1>",',
            '    agent_code="<agent_name>",',
            '    actuals={"actual": <0 or 1>},',
            '    outcome={"status": "complete|blocked|failed"}',
            ")",
            "# Returns: brier_score = (p_success - actual)^2",
            "```",
            "",
        ]
    )

    if blob2_required:
        lines.extend(
            [
                "**Required agent_claims fields:**",
                "",
            ]
        )
        for field in blob2_required:
            lines.append(f"- `{field}`")
        lines.append("")

    lines.extend(
        [
            "#### Calibration",
            "",
            "- **Brier Score**: `(p_success - actual)^2` - Lower is better calibrated",
            "- Target: < 0.05 (excellent), < 0.15 (good), > 0.25 (needs improvement)",
            "",
        ]
    )

    return "\n".join(lines)


def inject_blob_protocol(prompt: str) -> str:
    """Inject BLOB protocol documentation into agent prompt.

    Replaces <!-- INJECT:BLOB_PROTOCOL --> placeholder with database-sourced
    BLOB protocol documentation.

    Args:
        prompt: Agent prompt with injection placeholder

    Returns:
        Prompt with injected BLOB protocol content.
    """
    placeholder = "<!-- INJECT:BLOB_PROTOCOL -->"
    if placeholder not in prompt:
        return prompt

    # Fetch templates from database
    blob1_template = get_blob1_template()
    blob2_template = get_blob2_template()

    # Format for injection
    content = format_blob_protocol_for_injection(blob1_template, blob2_template)

    return prompt.replace(placeholder, content)


def inject_all_templates(prompt: str) -> str:
    """Apply all database-based template injections to a prompt.

    This is the main entry point for the injection system.
    Processes all injection placeholders in the prompt.

    Args:
        prompt: Agent prompt with injection placeholders

    Returns:
        Prompt with all injections applied.
    """
    # BLOB protocol injection (database-sourced)
    prompt = inject_blob_protocol(prompt)

    # Note: Other injections (OPERATIONAL_BEHAVIORS, HIERARCHY) remain
    # filesystem-based for now, handled by _inject_modular_content in
    # agent_handlers.py

    return prompt

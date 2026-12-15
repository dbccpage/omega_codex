"""
--- yaml
title: graphiti_handlers
file_name: graphiti_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Graphiti knowledge graph query handlers for MCP server.

Provides semantic search and temporal history queries over agent evaluations
stored in the Graphiti knowledge graph.

Sprint 041: STORY-041-004
"""

import logging
from typing import Any

import mcp.types as types

from anomalon_kernel.domain import Err, Ok, Result

from ..integrations import is_graphiti_enabled
from ..integrations.feature_flags import get_feature_flags

logger = logging.getLogger(__name__)


async def _search_agent_knowledge_logic(arguments: dict) -> Result[list[types.TextContent], str]:
    """Core logic for search_agent_knowledge, returning a Result."""
    query = arguments.get("query", "")
    agent_filter = arguments.get("agent_filter")
    limit = arguments.get("limit", 10)

    # Check if Graphiti is enabled
    if not is_graphiti_enabled():
        return Ok(
            [
                types.TextContent(
                    type="text",
                    text=(
                        "Graphiti is not enabled. Set GRAPHITI_ENABLED=true and ensure "
                        "Neo4j is running to use knowledge graph features.\n\n"
                        "Results: []"
                    ),
                )
            ]
        )

    try:
        # Lazy import to avoid loading heavy dependencies when disabled
        from ..integrations.graphiti_client import get_graphiti_client, is_graphiti_available

        if not is_graphiti_available():
            return Ok(
                [
                    types.TextContent(
                        type="text",
                        text=(
                            "Graphiti is enabled but not available. "
                            "Ensure graphiti-core is installed and Neo4j is running.\n\n"
                            "Results: []"
                        ),
                    )
                ]
            )

        client = await get_graphiti_client()
        if client is None:
            return Err("Failed to connect to Graphiti client.")

        config = get_feature_flags().graphiti

        # Build search filters
        group_ids = [config.group_id]

        # Execute semantic search
        results = await client.search(
            query=query,
            group_ids=group_ids,
            num_results=limit,
        )

        # Format results
        if not results:
            result_text = f"No facts found for query: '{query}'"
            if agent_filter:
                result_text += f" (agent: {agent_filter})"
            return Ok([types.TextContent(type="text", text=result_text + "\n\nResults: []")])

        # Filter by agent if specified
        formatted_results: list[dict[str, Any]] = []
        for fact in results:
            fact_text = getattr(fact, "fact", None) or getattr(fact, "content", str(fact))

            # If agent_filter is set, only include facts mentioning that agent
            if agent_filter and fact_text and agent_filter.lower() not in fact_text.lower():
                continue

            formatted_results.append(
                {
                    "fact": (fact_text[:500] if fact_text else ""),  # Truncate long facts
                    "uuid": getattr(fact, "uuid", None),
                }
            )

        output_lines = [
            f"Knowledge Graph Search Results for: '{query}'",
            f"Found {len(formatted_results)} relevant facts:",
            "",
        ]

        for i, search_result in enumerate(formatted_results[:limit], 1):
            output_lines.append(f"{i}. {search_result['fact']}")

        return Ok([types.TextContent(type="text", text="\n".join(output_lines))])

    except Exception as e:
        logger.error(f"Graphiti search error: {e}")
        return Err(f"Error searching knowledge graph: {e}")


async def handle_search_agent_knowledge(arguments: dict) -> list[types.TextContent]:
    """Search the knowledge graph for facts about agents, sprints, or tasks."""
    result = await _search_agent_knowledge_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return [types.TextContent(type="text", text=f"{result.error}\n\nResults: []")]


async def _get_agent_history_logic(arguments: dict) -> Result[list[types.TextContent], str]:
    """Core logic for get_agent_history, returning a Result."""
    agent_code = arguments.get("agent_code", "")
    sprint_filter = arguments.get("sprint_filter")
    limit = arguments.get("limit", 20)

    # Check if Graphiti is enabled
    if not is_graphiti_enabled():
        return Ok(
            [
                types.TextContent(
                    type="text",
                    text=(
                        "Graphiti is not enabled. Set GRAPHITI_ENABLED=true and ensure "
                        "Neo4j is running to use knowledge graph features.\n\n"
                        "History: []"
                    ),
                )
            ]
        )

    try:
        # Lazy import to avoid loading heavy dependencies when disabled
        from ..integrations.graphiti_client import get_graphiti_client, is_graphiti_available

        if not is_graphiti_available():
            return Ok(
                [
                    types.TextContent(
                        type="text",
                        text=(
                            "Graphiti is enabled but not available. "
                            "Ensure graphiti-core is installed and Neo4j is running.\n\n"
                            "History: []"
                        ),
                    )
                ]
            )

        client = await get_graphiti_client()
        if client is None:
            return Err("Failed to connect to Graphiti client.")

        config = get_feature_flags().graphiti

        # Build query for agent history
        query = f"What evaluations has {agent_code} completed?"
        if sprint_filter:
            query += f" in Sprint {sprint_filter}"

        # Search for evaluation episodes
        results = await client.search(
            query=query,
            group_ids=[config.group_id],
            num_results=limit,
        )

        # Also try to search for nodes related to the agent
        try:
            nodes = await client.search_nodes(
                query=f"{agent_code} agent",
                group_ids=[config.group_id],
                limit=5,
            )
        except Exception:
            nodes = []

        # Format results
        output_lines = [
            f"Agent History for: {agent_code}",
        ]

        if sprint_filter:
            output_lines.append(f"Sprint Filter: {sprint_filter}")

        output_lines.append("")

        # Add node information if found
        if nodes:
            output_lines.append("## Agent Entities")
            for node in nodes:
                name = getattr(node, "name", "unknown")
                summary = getattr(node, "summary", "")[:100]
                output_lines.append(f"- {name}: {summary}...")
            output_lines.append("")

        # Add evaluation facts
        if results:
            output_lines.append(f"## Evaluation History ({len(results)} records)")
            for i, fact in enumerate(results, 1):
                fact_text = getattr(fact, "fact", None) or getattr(fact, "content", str(fact))
                # Filter for agent-specific facts
                if fact_text and agent_code.lower() in fact_text.lower():
                    output_lines.append(f"{i}. {fact_text[:300]}...")
        else:
            output_lines.append("No evaluation history found in knowledge graph.")
            output_lines.append("")
            output_lines.append(
                "Note: Evaluations are synced to Graphiti when GRAPHITI_SYNC_BLOB=true. "
                "History will build up as agents submit BLOB evaluations."
            )

        return Ok([types.TextContent(type="text", text="\n".join(output_lines))])

    except Exception as e:
        logger.error(f"Graphiti history error: {e}")
        return Err(f"Error retrieving agent history: {e}")


async def handle_get_agent_history(arguments: dict) -> list[types.TextContent]:
    """Get temporal history of agent evaluations from the knowledge graph."""
    result = await _get_agent_history_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return [types.TextContent(type="text", text=f"{result.error}\n\nHistory: []")]

"""
--- yaml
title: ontology_handlers
file_name: ontology_handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Ontology Handlers for abstraction layer traversal.

Sprint 029 - STORY-029-009: Abstraction traversal MCP tools

Provides tools for navigating the abstraction ontology:
- list_abstraction_layers: List all layers in hierarchy order
- get_layer_details: Get full details for a specific layer
- get_layer_children: Get all entities contained by a layer
- get_layer_ancestors: Trace path from layer back to root
- find_layer_by_name: Find layer by name (exact or fuzzy)
"""

import logging
from typing import Any

from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..database import get_async_pool
from ..errors import error_response, internal_error, required_field_error

logger = logging.getLogger(__name__)


async def _list_abstraction_layers_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for list_abstraction_layers, returning a Result."""
    min_layer = arguments.get("min_layer", -1)
    max_layer = arguments.get("max_layer", 10)

    pool = await get_async_pool()

    try:
        async with pool.acquire() as conn:
            rows = await conn.fetch(
                """
                SELECT
                    layer_id,
                    layer_number,
                    name,
                    greek_name,
                    description,
                    contains_type,
                    technical_component
                FROM agents.abstraction_layers
                WHERE layer_number >= $1 AND layer_number <= $2
                ORDER BY layer_number, name
                """,
                min_layer,
                max_layer,
            )

            if not rows:
                return Ok([TextContent(type="text", text="No abstraction layers found.")])

            lines = ["# Abstraction Layers\n"]
            current_level = None

            for row in rows:
                if row["layer_number"] != current_level:
                    current_level = row["layer_number"]
                    lines.append(f"\n## Layer {current_level}")

                greek = f" ({row['greek_name']})" if row["greek_name"] else ""
                lines.append(f"\n### {row['name']}{greek}")
                if row["description"]:
                    lines.append(f"{row['description']}")
                if row["contains_type"]:
                    lines.append(f"- Contains: {row['contains_type']}")
                if row["technical_component"]:
                    lines.append(f"- Component: `{row['technical_component']}`")

            return Ok([TextContent(type="text", text="\n".join(lines))])

    except Exception as e:
        logger.exception("Failed to list abstraction layers")
        return Err(f"Failed to list abstraction layers: {e}")


async def handle_list_abstraction_layers(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """List all abstraction layers in hierarchy order."""
    result = await _list_abstraction_layers_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    return error_response(internal_error(result.error))


async def _get_layer_details_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for get_layer_details, returning a Result."""
    layer_name = arguments.get("layer_name")
    if not layer_name:
        return Err("layer_name is required")

    pool = await get_async_pool()

    try:
        async with pool.acquire() as conn:
            layer = await conn.fetchrow(
                """
                SELECT
                    layer_id, layer_number, name, greek_name, description,
                    contains_type, technical_component, created_at
                FROM agents.abstraction_layers
                WHERE name ILIKE $1
                """,
                layer_name,
            )

            if not layer:
                return Ok([TextContent(type="text", text=f"Layer not found: {layer_name}")])

            outgoing = await conn.fetch(
                """
                SELECT r.relation_type, t.name as target_name, t.layer_number as target_layer, r.description
                FROM agents.ontology_relations r
                JOIN agents.abstraction_layers t ON t.layer_id = r.target_layer_id
                WHERE r.source_layer_id = $1
                ORDER BY r.relation_type, t.layer_number
                """,
                layer["layer_id"],
            )

            incoming = await conn.fetch(
                """
                SELECT r.relation_type, s.name as source_name, s.layer_number as source_layer, r.description
                FROM agents.ontology_relations r
                JOIN agents.abstraction_layers s ON s.layer_id = r.source_layer_id
                WHERE r.target_layer_id = $1
                ORDER BY r.relation_type, s.layer_number
                """,
                layer["layer_id"],
            )

            greek = f" ({layer['greek_name']})" if layer["greek_name"] else ""
            lines = [f"# {layer['name']}{greek}", f"**Layer**: {layer['layer_number']}", ""]

            if layer["description"]:
                lines.extend([f"{layer['description']}", ""])
            if layer["contains_type"]:
                lines.append(f"**Contains**: {layer['contains_type']}")
            if layer["technical_component"]:
                lines.append(f"**Component**: `{layer['technical_component']}`")

            if outgoing:
                lines.append("\n## Outgoing Relations")
                for rel in outgoing:
                    lines.append(f"- **{rel['relation_type']}** -> {rel['target_name']} (L{rel['target_layer']})")

            if incoming:
                lines.append("\n## Incoming Relations")
                for rel in incoming:
                    lines.append(f"- **{rel['relation_type']}** <- {rel['source_name']} (L{rel['source_layer']})")

            return Ok([TextContent(type="text", text="\n".join(lines))])

    except Exception as e:
        logger.exception("Failed to get layer details")
        return Err(f"Failed to get layer details: {e}")


async def handle_get_layer_details(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """Get full details for a specific layer including relations."""
    result = await _get_layer_details_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    if result.error == "layer_name is required":
        return error_response(required_field_error("layer_name"))
    return error_response(internal_error(result.error))


async def _get_layer_children_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for get_layer_children, returning a Result."""
    layer_name = arguments.get("layer_name")
    if not layer_name:
        return Err("layer_name is required")

    relation_type = arguments.get("relation_type", "CONTAINS")
    recursive = arguments.get("recursive", False)

    pool = await get_async_pool()

    try:
        async with pool.acquire() as conn:
            if recursive:
                # Use recursive CTE to get all descendants
                rows = await conn.fetch(
                    """
                    WITH RECURSIVE descendants AS (
                        -- Base: direct children
                        SELECT
                            t.layer_id,
                            t.layer_number,
                            t.name,
                            t.greek_name,
                            1 as depth,
                            ARRAY[t.name] as path
                        FROM agents.abstraction_layers p
                        JOIN agents.ontology_relations r ON r.source_layer_id = p.layer_id
                        JOIN agents.abstraction_layers t ON t.layer_id = r.target_layer_id
                        WHERE p.name ILIKE $1
                          AND r.relation_type = $2::agents.ontology_relation_type

                        UNION ALL

                        -- Recursive: children of children
                        SELECT
                            t.layer_id,
                            t.layer_number,
                            t.name,
                            t.greek_name,
                            d.depth + 1,
                            d.path || t.name
                        FROM descendants d
                        JOIN agents.ontology_relations r ON r.source_layer_id = d.layer_id
                        JOIN agents.abstraction_layers t ON t.layer_id = r.target_layer_id
                        WHERE r.relation_type = $2::agents.ontology_relation_type
                    )
                    SELECT * FROM descendants
                    ORDER BY depth, layer_number, name
                    """,
                    layer_name,
                    relation_type,
                )
            else:
                # Direct children only
                rows = await conn.fetch(
                    """
                    SELECT
                        t.layer_id,
                        t.layer_number,
                        t.name,
                        t.greek_name,
                        1 as depth,
                        ARRAY[t.name] as path
                    FROM agents.abstraction_layers p
                    JOIN agents.ontology_relations r ON r.source_layer_id = p.layer_id
                    JOIN agents.abstraction_layers t ON t.layer_id = r.target_layer_id
                    WHERE p.name ILIKE $1
                      AND r.relation_type = $2::agents.ontology_relation_type
                    ORDER BY t.layer_number, t.name
                    """,
                    layer_name,
                    relation_type,
                )

            if not rows:
                return Ok([
                    TextContent(
                        type="text",
                        text=f"No children found for '{layer_name}' with relation '{relation_type}'",
                    )
                ])

            lines = [f"# Children of {layer_name}\n"]
            lines.append(f"**Relation**: {relation_type}")
            lines.append(f"**Recursive**: {recursive}\n")

            for row in rows:
                indent = "  " * (row["depth"] - 1)
                greek = f" ({row['greek_name']})" if row["greek_name"] else ""
                lines.append(f"{indent}- **{row['name']}**{greek} (L{row['layer_number']})")

            return Ok([TextContent(type="text", text="\n".join(lines))])

    except Exception as e:
        logger.exception("Failed to get layer children")
        return Err(f"Failed to get layer children: {e}")


async def handle_get_layer_children(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """Get all entities contained by a layer."""
    result = await _get_layer_children_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    if result.error == "layer_name is required":
        return error_response(required_field_error("layer_name"))
    return error_response(internal_error(result.error))


async def _get_layer_ancestors_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for get_layer_ancestors, returning a Result."""
    layer_name = arguments.get("layer_name")
    if not layer_name:
        return Err("layer_name is required")

    pool = await get_async_pool()

    try:
        async with pool.acquire() as conn:
            rows = await conn.fetch(
                """
                WITH RECURSIVE ancestors AS (
                    SELECT
                        l.layer_id,
                        l.layer_number,
                        l.name,
                        l.greek_name,
                        0 as depth,
                        ARRAY[l.name] as path
                    FROM agents.abstraction_layers l
                    WHERE l.name ILIKE $1

                    UNION ALL

                    SELECT
                        p.layer_id,
                        p.layer_number,
                        p.name,
                        p.greek_name,
                        a.depth + 1,
                        p.name || a.path
                    FROM ancestors a
                    JOIN agents.ontology_relations r ON r.target_layer_id = a.layer_id
                    JOIN agents.abstraction_layers p ON p.layer_id = r.source_layer_id
                    WHERE r.relation_type = 'CONTAINS'
                )
                SELECT * FROM ancestors
                ORDER BY depth DESC
                """,
                layer_name,
            )

            if not rows:
                return Ok([TextContent(type="text", text=f"Layer not found: {layer_name}")])

            lines = [f"# Ancestors of {layer_name}\n"]
            path_names = [row["name"] for row in rows]
            lines.append(f"**Path**: {' > '.join(path_names)}\n")

            for row in rows:
                greek = f" ({row['greek_name']})" if row["greek_name"] else ""
                indent = "  " * row["depth"]
                prefix = "-- " if row["depth"] > 0 else ""
                lines.append(f"{indent}{prefix}**{row['name']}**{greek} (L{row['layer_number']})")

            return Ok([TextContent(type="text", text="\n".join(lines))])

    except Exception as e:
        logger.exception("Failed to get layer ancestors")
        return Err(f"Failed to get layer ancestors: {e}")


async def handle_get_layer_ancestors(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """Trace path from a layer back to the root."""
    result = await _get_layer_ancestors_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    if result.error == "layer_name is required":
        return error_response(required_field_error("layer_name"))
    return error_response(internal_error(result.error))


async def _find_layer_by_name_logic(arguments: dict[str, Any]) -> Result[list[TextContent], str]:
    """Core logic for find_layer_by_name, returning a Result."""
    query = arguments.get("query")
    if not query:
        return Err("query is required")

    limit = arguments.get("limit", 10)

    pool = await get_async_pool()

    try:
        async with pool.acquire() as conn:
            rows = await conn.fetch(
                """
                SELECT
                    layer_id,
                    layer_number,
                    name,
                    greek_name,
                    description
                FROM agents.abstraction_layers
                WHERE name ILIKE $1
                   OR greek_name ILIKE $1
                   OR description ILIKE $1
                ORDER BY
                    CASE WHEN name ILIKE $2 THEN 0 ELSE 1 END,
                    layer_number
                LIMIT $3
                """,
                f"%{query}%",
                query,
                limit,
            )

            if not rows:
                return Ok([TextContent(type="text", text=f"No layers found matching: {query}")])

            lines = [f"# Search Results for '{query}'\n"]

            for row in rows:
                greek = f" ({row['greek_name']})" if row["greek_name"] else ""
                lines.append(f"- **{row['name']}**{greek} (L{row['layer_number']})")
                if row["description"]:
                    desc = row["description"][:100] + "..." if len(row["description"]) > 100 else row["description"]
                    lines.append(f"  {desc}")

            return Ok([TextContent(type="text", text="\n".join(lines))])

    except Exception as e:
        logger.exception("Failed to find layers")
        return Err(f"Failed to find layers: {e}")


async def handle_find_layer_by_name(
    arguments: dict[str, Any],
) -> list[TextContent]:
    """Find layers by name (supports fuzzy matching)."""
    result = await _find_layer_by_name_logic(arguments)
    if isinstance(result, Ok):
        return result.value
    if result.error == "query is required":
        return error_response(required_field_error("query"))
    return error_response(internal_error(result.error))

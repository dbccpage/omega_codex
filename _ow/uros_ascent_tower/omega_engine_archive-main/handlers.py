"""
--- yaml
title: handlers
file_name: handlers.py
file_location: ~/anomalon/anomalon_kernel/agents/content/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Content Factory MCP tool handlers.

Provides 5 tools for content pipeline management:
- create_content_item - Create content item from source
- submit_bias_check - Submit content for bias analysis
- validate_latex - Validate LaTeX rendering
- publish_content - Publish to target platform
- get_content_status - Get content pipeline status

STORY-027-02: MCP Tool Handlers for Content Factory
"""

import asyncio
import json
import re
from typing import Any
from uuid import UUID

import structlog
from mcp.types import TextContent

from anomalon_kernel.domain import Err, Ok, Result

from ..errors import (
    database_error,
    database_unavailable_error,
    error_response,
    not_found_error,
    required_field_error,
    validation_error,
)
from .domain.value_objects import ContentStatus
from .infrastructure.postgres import ContentRepository, get_content_pool

logger = structlog.get_logger()

# Valid source types
VALID_SOURCE_TYPES = {"triangles", "sadc", "erc", "url"}

# Valid publish targets
VALID_TARGETS = {"hugo", "wordpress", "youtube", "tiktok"}


def success_response(data: dict) -> list[TextContent]:
    """Create successful response with data.

    Args:
        data: Response data

    Returns:
        List containing TextContent with JSON
    """
    return [TextContent(type="text", text=json.dumps({"success": True, **data}, indent=2))]


async def _create_content_item_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for create_content_item, returning a Result."""
    source_path = arguments.get("source_path")
    source_type = arguments.get("source_type")
    title = arguments.get("title")
    metadata = arguments.get("metadata")

    # Validate required fields
    if not source_path:
        return Err("source_path is required")
    if not source_type:
        return Err("source_type is required")
    if not title:
        return Err("title is required")

    # Validate source type
    if source_type not in VALID_SOURCE_TYPES:
        return Err(f"source_type must be one of: {', '.join(VALID_SOURCE_TYPES)}")

    pool = await get_content_pool()
    if pool is None:
        return Err("Database unavailable")

    try:
        async with pool.acquire() as conn:
            repo = ContentRepository(conn)
            item = await repo.create_content_item(
                source_path=source_path,
                source_type=source_type,
                title=title,
                metadata=metadata,
            )

            logger.info(
                "Content item created",
                content_id=str(item.content_id),
                source_type=source_type,
            )

            return Ok({
                "content_id": str(item.content_id),
                "source_path": item.source_path,
                "source_type": item.source_type.value,
                "title": item.title,
                "status": item.status.value,
                "created_at": item.created_at.isoformat(),
            })

    except asyncio.CancelledError:
        logger.warning("create_content_item cancelled")
        raise
    except Exception as e:
        logger.error("Failed to create content item", error=str(e))
        return Err(f"Failed to create content item: {e}")


async def handle_create_content_item(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle create_content_item MCP tool call."""
    result = await _create_content_item_logic(arguments)
    if isinstance(result, Ok):
        return success_response(result.value)
    if "is required" in result.error:
        field = result.error.split(" is required")[0]
        return error_response(required_field_error(field))
    if "must be one of" in result.error:
        return error_response(validation_error(result.error))
    if result.error == "Database unavailable":
        return error_response(database_unavailable_error())
    return error_response(database_error("create_content_item", result.error))


async def _submit_bias_check_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for submit_bias_check, returning a Result."""
    content_id_str = arguments.get("content_id")
    content_text = arguments.get("content_text")

    # Validate required fields
    if not content_id_str:
        return Err("content_id is required")
    if not content_text:
        return Err("content_text is required")

    try:
        content_id = UUID(content_id_str)
    except ValueError:
        return Err("content_id must be a valid UUID")

    pool = await get_content_pool()
    if pool is None:
        return Err("Database unavailable")

    try:
        async with pool.acquire() as conn:
            repo = ContentRepository(conn)

            # Verify content exists
            item = await repo.get_content_item(content_id)
            if item is None:
                return Err(f"content_item not found: {content_id_str}")

            # Simple bias detection (placeholder - would use actual bias detector)
            findings = []
            score = 0.0

            # Check for loaded language patterns
            bias_patterns = [
                (r"\b(obviously|clearly|everyone knows)\b", "Assumes reader agreement"),
                (r"\b(always|never|impossible)\b", "Absolute language"),
                (r"\b(stupid|idiotic|moronic)\b", "Derogatory language"),
            ]

            for pattern, finding in bias_patterns:
                if re.search(pattern, content_text, re.IGNORECASE):
                    findings.append(finding)
                    score += 0.2

            score = min(score, 1.0)
            passed = score < 0.5

            # Save result
            check_result = await repo.save_bias_check(
                content_id=content_id,
                passed=passed,
                score=score,
                findings=findings,
            )

            # Update content status
            if passed:
                await repo.update_status(content_id, ContentStatus.SEO_CHECK)

            logger.info(
                "Bias check completed",
                content_id=content_id_str,
                passed=passed,
                score=score,
            )

            return Ok({
                "content_id": content_id_str,
                "passed": check_result.passed,
                "score": check_result.score,
                "findings": check_result.findings,
                "checked_at": check_result.checked_at.isoformat(),
            })

    except asyncio.CancelledError:
        logger.warning("submit_bias_check cancelled")
        raise
    except Exception as e:
        logger.error("Failed to submit bias check", error=str(e))
        return Err(f"Failed to submit bias check: {e}")


async def handle_submit_bias_check(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle submit_bias_check MCP tool call."""
    result = await _submit_bias_check_logic(arguments)
    if isinstance(result, Ok):
        return success_response(result.value)
    if "is required" in result.error:
        field = result.error.split(" is required")[0]
        return error_response(required_field_error(field))
    if "valid UUID" in result.error:
        return error_response(validation_error(result.error))
    if result.error == "Database unavailable":
        return error_response(database_unavailable_error())
    if "not found" in result.error:
        return error_response(not_found_error("content_item", arguments.get("content_id", "")))
    return error_response(database_error("submit_bias_check", result.error))


async def _validate_latex_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for validate_latex, returning a Result."""
    content_id_str = arguments.get("content_id")
    content_text = arguments.get("content_text")

    # Validate required fields
    if not content_id_str:
        return Err("content_id is required")
    if not content_text:
        return Err("content_text is required")

    try:
        content_id = UUID(content_id_str)
    except ValueError:
        return Err("content_id must be a valid UUID")

    pool = await get_content_pool()
    if pool is None:
        return Err("Database unavailable")

    try:
        async with pool.acquire() as conn:
            repo = ContentRepository(conn)

            # Verify content exists
            item = await repo.get_content_item(content_id)
            if item is None:
                return Err(f"content_item not found: {content_id_str}")

            # Extract and validate LaTeX blocks
            latex_pattern = r"\$\$(.*?)\$\$|\$([^$]+)\$"
            matches = re.findall(latex_pattern, content_text, re.DOTALL)
            blocks_checked = len(matches)

            errors = []
            # Simple validation (placeholder - would use actual LaTeX parser)
            for match in matches:
                block = match[0] or match[1]
                # Check for common LaTeX errors
                if block.count("{") != block.count("}"):
                    errors.append(f"Unbalanced braces in: {block[:50]}...")
                if block.count("\\begin") != block.count("\\end"):
                    errors.append(f"Unbalanced environment in: {block[:50]}...")

            valid = len(errors) == 0

            # Save result
            validation_result = await repo.save_latex_validation(
                content_id=content_id,
                valid=valid,
                errors=errors,
                blocks_checked=blocks_checked,
            )

            # Update content status
            if valid:
                await repo.update_status(content_id, ContentStatus.READY)

            logger.info(
                "LaTeX validation completed",
                content_id=content_id_str,
                valid=valid,
                blocks_checked=blocks_checked,
            )

            return Ok({
                "content_id": content_id_str,
                "valid": validation_result.valid,
                "errors": validation_result.errors,
                "blocks_checked": validation_result.blocks_checked,
                "validated_at": validation_result.validated_at.isoformat(),
            })

    except asyncio.CancelledError:
        logger.warning("validate_latex cancelled")
        raise
    except Exception as e:
        logger.error("Failed to validate LaTeX", error=str(e))
        return Err(f"Failed to validate LaTeX: {e}")


async def handle_validate_latex(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle validate_latex MCP tool call."""
    result = await _validate_latex_logic(arguments)
    if isinstance(result, Ok):
        return success_response(result.value)
    if "is required" in result.error:
        field = result.error.split(" is required")[0]
        return error_response(required_field_error(field))
    if "valid UUID" in result.error:
        return error_response(validation_error(result.error))
    if result.error == "Database unavailable":
        return error_response(database_unavailable_error())
    if "not found" in result.error:
        return error_response(not_found_error("content_item", arguments.get("content_id", "")))
    return error_response(database_error("validate_latex", result.error))


async def _publish_content_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for publish_content, returning a Result."""
    content_id_str = arguments.get("content_id")
    output_id_str = arguments.get("output_id")
    target = arguments.get("target")

    # Validate required fields
    if not content_id_str:
        return Err("content_id is required")
    if not output_id_str:
        return Err("output_id is required")
    if not target:
        return Err("target is required")

    # Validate target
    if target not in VALID_TARGETS:
        return Err(f"target must be one of: {', '.join(VALID_TARGETS)}")

    try:
        content_id = UUID(content_id_str)
        output_id = UUID(output_id_str)
    except ValueError:
        return Err("content_id and output_id must be valid UUIDs")

    pool = await get_content_pool()
    if pool is None:
        return Err("Database unavailable")

    try:
        async with pool.acquire() as conn:
            repo = ContentRepository(conn)

            # Verify content exists
            item = await repo.get_content_item(content_id)
            if item is None:
                return Err(f"content_item not found: {content_id_str}")

            # Update status to publishing
            await repo.update_status(content_id, ContentStatus.PUBLISHING)

            # Placeholder publication logic
            # In real implementation, would call Hugo/WordPress APIs
            success = True
            url = None
            error_msg = None

            if target == "hugo":
                url = f"https://ooutwire.com/posts/{item.title.lower().replace(' ', '-')}"
            elif target == "wordpress":
                url = f"https://ooutwire.com/blog/{item.title.lower().replace(' ', '-')}"
            else:
                # YouTube/TikTok would need actual API integration
                success = False
                error_msg = f"Publishing to {target} not yet implemented"

            # Save result
            pub_result = await repo.save_publication(
                content_id=content_id,
                output_id=output_id,
                target=target,
                success=success,
                url=url,
                error=error_msg,
            )

            # Update final status
            if success:
                await repo.update_status(content_id, ContentStatus.PUBLISHED)
            else:
                await repo.update_status(content_id, ContentStatus.FAILED)

            logger.info(
                "Content published",
                content_id=content_id_str,
                target=target,
                success=success,
            )

            return Ok({
                "content_id": content_id_str,
                "output_id": output_id_str,
                "target": target,
                "success": pub_result.success,
                "url": pub_result.url,
                "error": pub_result.error,
                "published_at": pub_result.published_at.isoformat(),
            })

    except asyncio.CancelledError:
        logger.warning("publish_content cancelled")
        raise
    except Exception as e:
        logger.error("Failed to publish content", error=str(e))
        return Err(f"Failed to publish content: {e}")


async def handle_publish_content(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle publish_content MCP tool call."""
    result = await _publish_content_logic(arguments)
    if isinstance(result, Ok):
        return success_response(result.value)
    if "is required" in result.error:
        field = result.error.split(" is required")[0]
        return error_response(required_field_error(field))
    if "must be one of" in result.error or "valid UUIDs" in result.error:
        return error_response(validation_error(result.error))
    if result.error == "Database unavailable":
        return error_response(database_unavailable_error())
    if "not found" in result.error:
        return error_response(not_found_error("content_item", arguments.get("content_id", "")))
    return error_response(database_error("publish_content", result.error))


async def _get_content_status_logic(arguments: dict[str, Any]) -> Result[dict, str]:
    """Core logic for get_content_status, returning a Result."""
    content_id_str = arguments.get("content_id")

    # Validate required fields
    if not content_id_str:
        return Err("content_id is required")

    try:
        content_id = UUID(content_id_str)
    except ValueError:
        return Err("content_id must be a valid UUID")

    pool = await get_content_pool()
    if pool is None:
        return Err("Database unavailable")

    try:
        async with pool.acquire() as conn:
            repo = ContentRepository(conn)

            status = await repo.get_content_status_detail(content_id)
            if status is None:
                return Err(f"content_item not found: {content_id_str}")

            logger.info(
                "Content status retrieved",
                content_id=content_id_str,
                status=status["content_item"]["status"],
            )

            return Ok(status)

    except asyncio.CancelledError:
        logger.warning("get_content_status cancelled")
        raise
    except Exception as e:
        logger.error("Failed to get content status", error=str(e))
        return Err(f"Failed to get content status: {e}")


async def handle_get_content_status(arguments: dict[str, Any]) -> list[TextContent]:
    """Handle get_content_status MCP tool call."""
    result = await _get_content_status_logic(arguments)
    if isinstance(result, Ok):
        return success_response(result.value)
    if "is required" in result.error:
        field = result.error.split(" is required")[0]
        return error_response(required_field_error(field))
    if "valid UUID" in result.error:
        return error_response(validation_error(result.error))
    if result.error == "Database unavailable":
        return error_response(database_unavailable_error())
    if "not found" in result.error:
        return error_response(not_found_error("content_item", arguments.get("content_id", "")))
    return error_response(database_error("get_content_status", result.error))

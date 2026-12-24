"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/content/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Content Factory module for MCP server.

Provides tools for managing content pipeline:
- create_content_item - Create content item from source
- submit_bias_check - Submit content for bias analysis
- validate_latex - Validate LaTeX rendering
- publish_content - Publish to target platform
- get_content_status - Get content pipeline status

STORY-027-02: MCP Tool Handlers for Content Factory
"""

from .handlers import (
    handle_create_content_item,
    handle_get_content_status,
    handle_publish_content,
    handle_submit_bias_check,
    handle_validate_latex,
)

__all__ = [
    "handle_create_content_item",
    "handle_submit_bias_check",
    "handle_validate_latex",
    "handle_publish_content",
    "handle_get_content_status",
]

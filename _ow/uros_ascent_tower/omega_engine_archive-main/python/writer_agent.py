"""
--- yaml
title: writer_agent
file_name: writer_agent.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/writer_agent.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
writer-agent Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Writer Agent

> **Hierarchy**: anomalon -> writer-agent

Content Writer. Creates blog posts and long-form content.

## Skills

- writer-agent

## Scope

Agent for writer-agent capabilities.
"""

ASPECT = Aspect(
    name="writer-agent",
    description="Content Writer. Creates blog posts and long-form content. Use for article writing, blog posts, copywriting, content drafts, and editorial content. Triggers on \"write\", \"blog\", \"article\", \"content\", \"copy\", \"draft\", \"editorial\".",
    kind="Agent"
)

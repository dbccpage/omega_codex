"""
--- yaml
title: documentation
file_name: documentation.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/documentation.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
documentation Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Documentation

> **Hierarchy**: anomalon -> documentation

Technical Writer. Technical documentation, API docs, and knowledge management.

## Skills

- documentation

## Scope

Agent for documentation capabilities.
"""

ASPECT = Aspect(
    name="documentation",
    description="Technical Writer. Technical documentation, API docs, and knowledge management. Use for README files, API documentation, user guides, architecture docs, and documentation standards. Triggers on \"documentation\", \"docs\", \"README\", \"API docs\", \"guide\", \"technical writing\".",
    kind="Agent"
)

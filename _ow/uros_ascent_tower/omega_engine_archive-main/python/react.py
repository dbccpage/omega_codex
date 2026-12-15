"""
--- yaml
title: react
file_name: react.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/react.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
react Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# React

> **Hierarchy**: anomalon -> react

React development including hooks, state management, and modernization patterns. Use for React components, state management decisions, or upgrading React codebases.

## Skills

- react

## Scope

Agent for react capabilities.
"""

ASPECT = Aspect(
    name="react",
    description="React development including hooks, state management, and modernization patterns. Use for React components, state management decisions, or upgrading React codebases.",
    kind="Agent"
)

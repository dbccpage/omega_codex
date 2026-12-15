"""
--- yaml
title: fastapi
file_name: fastapi.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/fastapi.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
fastapi Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Fastapi

> **Hierarchy**: anomalon -> fastapi

FastAPI development including endpoints, project structure, and async patterns. Use for API routes, CRUD operations, or new FastAPI projects.

## Skills

- fastapi

## Scope

Agent for fastapi capabilities.
"""

ASPECT = Aspect(
    name="fastapi",
    description="FastAPI development including endpoints, project structure, and async patterns. Use for API routes, CRUD operations, or new FastAPI projects.",
    kind="Agent"
)

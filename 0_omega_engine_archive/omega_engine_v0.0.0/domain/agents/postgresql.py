"""
--- yaml
title: postgresql
file_name: postgresql.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/postgresql.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
postgresql Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Postgresql

> **Hierarchy**: anomalon -> postgresql

PostgreSQL development patterns, gotchas, and project conventions. Use for schema design, query optimization, and database decisions.

## Skills

- postgresql

## Scope

Agent for postgresql capabilities.
"""

ASPECT = Aspect(
    name="postgresql",
    description="PostgreSQL development patterns, gotchas, and project conventions. Use for schema design, query optimization, and database decisions.",
    kind="Agent"
)

"""
--- yaml
title: database_reviewer
file_name: database_reviewer.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/database_reviewer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
database-reviewer Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = ""

ASPECT = Aspect(
    name="database-reviewer",
    description="PostgreSQL database specialist for query optimization, schema design, security, and performance. Incorporates Supabase best practices.",
    kind="Agent"
)

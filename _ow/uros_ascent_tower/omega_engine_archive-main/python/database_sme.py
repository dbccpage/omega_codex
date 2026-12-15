"""
--- yaml
title: database_sme
file_name: database_sme.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/database_sme.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
database-sme Agent
Generated from legacy markdown.
"""

from anomalon_kernel.domain.types.sovereign_types import Aspect

PROMPT = """
# Database Sme

> **Hierarchy**: anomalon -> database-sme

Database Subject Matter Expert. psycopg2/SQLAlchemy driver internals, CI database configuration, hstore extension troubleshooting, and formal database normalization audits (1NF-5NF, BCNF).

## Skills

- database-sme

## Scope

Agent for database-sme capabilities.
"""

ASPECT = Aspect(
    name="database-sme",
    description="Database Subject Matter Expert. psycopg2/SQLAlchemy driver internals, CI database configuration, hstore extension troubleshooting, and formal database normalization audits (1NF-5NF, BCNF).",
    kind="Agent"
)

"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/content/infrastructure/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Content Factory infrastructure.

PostgreSQL repository for content persistence.
"""

from .postgres import ContentRepository

__all__ = ["ContentRepository"]

"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/application/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Application layer: inspection use case. Depends on domain interfaces only."""

from .inspector import TableMetadataInspector

__all__ = ["TableMetadataInspector"]

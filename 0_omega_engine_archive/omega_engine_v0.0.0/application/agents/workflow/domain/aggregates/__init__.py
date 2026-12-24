"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/domain/aggregates/
status: Goo
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Domain aggregates."""

from .workflow_instance import EvalSubmission, UnitOfWork, WorkflowInstance

__all__ = ["WorkflowInstance", "UnitOfWork", "EvalSubmission"]

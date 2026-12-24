"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Workflow metadata inspection: Clean Architecture for table-structure checks.

Domain: TableColumn, ILogger, IDatabaseProvider, IWorkflowMetadataRepository.
Infrastructure: PostgresContext, PostgresMetadataRepository, StructLogService.
Application: TableMetadataInspector.
"""

from .application.inspector import TableMetadataInspector
from .domain.interfaces import IDatabaseProvider, ILogger, IWorkflowMetadataRepository
from .domain.models import TableColumn

__all__ = [
    "TableColumn",
    "ILogger",
    "IDatabaseProvider",
    "IWorkflowMetadataRepository",
    "TableMetadataInspector",
]

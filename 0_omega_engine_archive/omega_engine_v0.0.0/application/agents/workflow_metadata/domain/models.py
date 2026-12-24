"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/domain/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Pure domain models. No database or driver dependencies."""

from typing import NamedTuple


class TableColumn(NamedTuple):
    """Immutable representation of a database column from information_schema."""

    name: str
    data_type: str
    is_nullable: bool

"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/domain/metadata/
status: Mature
invariance_level: Tier 3
logic_system: Category Theory / DDD
substrate: Python
---
"""

from typing import NamedTuple


class TableColumn(NamedTuple):
    """Immutable representation of a database column from information_schema."""

    name: str
    data_type: str
    is_nullable: bool

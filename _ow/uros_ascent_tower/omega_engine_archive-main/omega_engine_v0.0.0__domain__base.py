"""
--- yaml
title: base
file_name: base.py
file_location: ~/anomalon/anomalon_kernel/domain/base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from sqlalchemy.orm import DeclarativeBase

class Base(DeclarativeBase):
    """Base class for domain entities."""
    pass

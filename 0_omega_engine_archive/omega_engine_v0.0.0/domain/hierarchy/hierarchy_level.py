"""
--- yaml
title: hierarchy_level
file_name: hierarchy_level.py
file_location: ~/anomalon/anomalon_kernel/domain/hierarchy/hierarchy_level.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional

from sqlalchemy import Integer, String, Text
from sqlalchemy.orm import Mapped, mapped_column

from anomalon_kernel.domain.base import Base

class HierarchyLevel(Base):
    """Anomalon hierarchy level definitions."""

    __tablename__ = "hierarchy_levels"
    __table_args__ = {"schema": "agents"}

    level_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    level_code: Mapped[str] = mapped_column(String(20), unique=True)
    level_name: Mapped[str] = mapped_column(String(100))
    max_children: Mapped[int] = mapped_column(Integer)
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    def __repr__(self) -> str:
        return f"<HierarchyLevel {self.level_code}: {self.level_name}>"

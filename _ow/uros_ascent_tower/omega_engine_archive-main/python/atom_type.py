"""
--- yaml
title: atom_type
file_name: atom_type.py
file_location: ~/anomalon/anomalon_kernel/domain/content/value_objects/atom_type.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

AtomType Value Object.

Reference table for atom types.
Defines the 7 atom types (A-G) with their characteristics.

Sprint 105: STORY-105-002 - Extracted from models/content.py
"""

from __future__ import annotations

from sqlalchemy import Integer, String, Text
from sqlalchemy.orm import Mapped, mapped_column

from backend.domain.shared_kernel import Base

CONTENT_SCHEMA = "content"


class AtomType(Base):
    """Reference table for atom types.

    Defines the 7 atom types (A-G) with their characteristics.
    """

    __tablename__ = "atom_types"
    __table_args__ = {"schema": CONTENT_SCHEMA}

    atom_type: Mapped[str] = mapped_column(String(50), primary_key=True)
    atom_letter: Mapped[str] = mapped_column(String(1), unique=True, nullable=False)
    description: Mapped[str | None] = mapped_column(Text, nullable=True)
    typical_duration_seconds: Mapped[int | None] = mapped_column(Integer, nullable=True)
    primary_platform: Mapped[str | None] = mapped_column(String(50), nullable=True)

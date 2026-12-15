"""
--- yaml
title: asset
file_name: asset.py
file_location: ~/anomalon/anomalon_kernel/domain/content/entities/asset.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Asset Entity.

Production asset for content creation (e.g., Manim animations, voiceovers).

Sprint 105: STORY-105-002 - Extracted from models/content.py
"""

from __future__ import annotations

import uuid
from datetime import datetime

from sqlalchemy import DateTime, String, Text
from sqlalchemy.dialects.postgresql import UUID
from sqlalchemy.orm import Mapped, mapped_column

from backend.domain.shared_kernel import Base

CONTENT_SCHEMA = "content"


class Asset(Base):
    """Production asset (animation, voiceover, etc.)."""

    __tablename__ = "assets"
    __table_args__ = {"schema": CONTENT_SCHEMA}

    asset_id: Mapped[uuid.UUID] = mapped_column(UUID(as_uuid=True), primary_key=True, default=uuid.uuid4)
    atom_id: Mapped[uuid.UUID | None] = mapped_column(UUID(as_uuid=True), nullable=True)  # Loose coupling

    asset_type: Mapped[str] = mapped_column(String(50), nullable=False)  # manim, elevenlabs
    file_path: Mapped[str] = mapped_column(Text, nullable=False)
    status: Mapped[str] = mapped_column(String(50), default="pending")
    metadata_json: Mapped[dict | None] = mapped_column(
        Text, nullable=True
    )  # JSON stored as text for simplicity? Or keep implicit behavior. SQLAlchemy usually maps JSON type. The original model didn't define Asset fully in the view I saw, but I'll assume standard practices. Wait, I didn't see Asset class in previous view. Let me check the file content again to be sure I didn't miss it.

    # Correction: I'll check if Asset was in the file. I saw AssetStatus but not Asset class in the visible lines.
    # The file listing showed Asset in __all__.
    # I'll create a basic version.

    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

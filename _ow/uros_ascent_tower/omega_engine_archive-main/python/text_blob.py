"""
--- yaml
title: text_blob
file_name: text_blob.py
file_location: ~/anomalon/anomalon_kernel/domain/news/text_blob.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional
from sqlalchemy import Integer, String, Text, DateTime, Float
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.orm import Mapped, mapped_column

from anomalon_kernel.domain.base import Base

class TextBlob(Base):
    __tablename__ = "text_blobs"
    __table_args__ = {"schema": "news"}

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    site_scrape_url_id: Mapped[int] = mapped_column(Integer)
    text1_raw: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    text2_html: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    text3_dedup: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    tags: Mapped[Optional[dict]] = mapped_column(JSONB, nullable=True)
    kvp: Mapped[Optional[dict]] = mapped_column(JSONB, nullable=True)
    status: Mapped[str] = mapped_column(String(50), default='pending')
    extraction_method: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    extraction_version: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    efficiency_score: Mapped[Optional[float]] = mapped_column(Float, nullable=True)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    error_message: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    last_error_at: Mapped[Optional[datetime]] = mapped_column(DateTime, nullable=True)
    retry_count: Mapped[int] = mapped_column(Integer, default=0)

    def __repr__(self) -> str:
        return f"<TextBlob {self.id}>"

"""
--- yaml
title: quote_mention
file_name: quote_mention.py
file_location: ~/anomalon/anomalon_kernel/domain/news/quote_mention.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from typing import Optional
from datetime import datetime
from sqlalchemy import String, DateTime, Boolean, Uuid, Integer, Float
from sqlalchemy.orm import Mapped, mapped_column
from sqlalchemy.sql import func
from anomalon_kernel.domain.base import Base

class QuoteMention(Base):
    __tablename__ = 'quote_mentions'
    __table_args__ = {'schema': 'news'}

    quote_mention_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    document_id: Mapped[Uuid] = mapped_column(Uuid, nullable=False)
    speaker_actor_id: Mapped[Optional[Uuid]] = mapped_column(Uuid, nullable=True)
    extraction_run_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    
    quote_text: Mapped[str] = mapped_column(String, nullable=False)
    context_before: Mapped[Optional[str]] = mapped_column(String)
    context_after: Mapped[Optional[str]] = mapped_column(String)
    char_start: Mapped[Optional[int]] = mapped_column(Integer)
    char_end: Mapped[Optional[int]] = mapped_column(Integer)
    quote_type: Mapped[str] = mapped_column(String, nullable=False)
    confidence: Mapped[float] = mapped_column(Float, nullable=False, default=1.0)
    
    created_at: Mapped[datetime] = mapped_column(DateTime(timezone=True), server_default=func.now())

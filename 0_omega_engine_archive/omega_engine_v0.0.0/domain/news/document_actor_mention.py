"""
--- yaml
title: document_actor_mention
file_name: document_actor_mention.py
file_location: ~/anomalon/anomalon_kernel/domain/news/document_actor_mention.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from typing import Optional
from datetime import datetime
from sqlalchemy import String, DateTime, Boolean, Uuid, Integer
from sqlalchemy.orm import Mapped, mapped_column
from sqlalchemy.sql import func
from anomalon_kernel.domain.base import Base

class DocumentActorMention(Base):
    __tablename__ = 'document_actor_mentions'
    __table_args__ = {'schema': 'news'}

    document_actor_mention_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    document_id: Mapped[Uuid] = mapped_column(Uuid, nullable=False)
    actor_id: Mapped[Uuid] = mapped_column(Uuid, nullable=False)
    
    mention_text: Mapped[str] = mapped_column(String, nullable=False)
    char_start: Mapped[Optional[int]] = mapped_column(Integer)
    char_end: Mapped[Optional[int]] = mapped_column(Integer)
    mention_type: Mapped[str] = mapped_column(String, nullable=False)
    is_speaker: Mapped[bool] = mapped_column(Boolean, default=False)
    
    created_at: Mapped[datetime] = mapped_column(DateTime(timezone=True), server_default=func.now())

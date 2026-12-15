"""
--- yaml
title: actor
file_name: actor.py
file_location: ~/anomalon/anomalon_kernel/domain/news/actor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from typing import Optional
from datetime import datetime
from sqlalchemy import String, Integer, DateTime, Uuid
from sqlalchemy.orm import Mapped, mapped_column
from sqlalchemy.sql import func
from anomalon_kernel.domain.base import Base

class Actor(Base):
    __tablename__ = 'actors'
    __table_args__ = {'schema': 'news'}

    actor_id: Mapped[Uuid] = mapped_column(Uuid, primary_key=True) 
    
    canonical_name: Mapped[str] = mapped_column(String, nullable=False)
    created_at: Mapped[datetime] = mapped_column(DateTime(timezone=True), server_default=func.now())

class ActorAlias(Base):
    __tablename__ = 'actor_aliases'
    __table_args__ = {'schema': 'news'}

    alias_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    actor_id: Mapped[Uuid] = mapped_column(Uuid, nullable=False) # FK to actors
    alias_text: Mapped[str] = mapped_column(String, nullable=False)
    created_at: Mapped[datetime] = mapped_column(DateTime(timezone=True), server_default=func.now())

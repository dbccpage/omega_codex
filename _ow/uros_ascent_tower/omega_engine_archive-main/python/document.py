"""
--- yaml
title: document
file_name: document.py
file_location: ~/anomalon/anomalon_kernel/domain/news/document.py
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

class Document(Base):
    __tablename__ = 'documents'
    __table_args__ = {'schema': 'news'}

    document_id: Mapped[Uuid] = mapped_column(Uuid, primary_key=True)
    site_scrape_url_id: Mapped[int] = mapped_column(Integer, nullable=False)
    is_processed: Mapped[bool] = mapped_column(Boolean, default=False)
    ingested_at: Mapped[datetime] = mapped_column(DateTime(timezone=True), server_default=func.now())

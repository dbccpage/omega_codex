"""
--- yaml
title: raw_scrape
file_name: raw_scrape.py
file_location: ~/anomalon/anomalon_kernel/domain/news/raw_scrape.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional

from sqlalchemy import Integer, String, Text, DateTime
from sqlalchemy.orm import Mapped, mapped_column

from anomalon_kernel.domain.base import Base

class RawScrape(Base):
    __tablename__ = "raw_scrapes"
    __table_args__ = {"schema": "news"}

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    site_scrape_url_id: Mapped[int] = mapped_column(Integer)
    url: Mapped[str] = mapped_column(Text)
    scraped: Mapped[Optional[str]] = mapped_column(Text, nullable=True) # HTML content
    status: Mapped[str] = mapped_column(String(50), default='pending')
    scraped_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)
    error_message: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    last_error_at: Mapped[Optional[datetime]] = mapped_column(DateTime, nullable=True)
    retry_count: Mapped[int] = mapped_column(Integer, default=0)

    def __repr__(self) -> str:
        return f"<RawScrape {self.id}: {self.url}>"

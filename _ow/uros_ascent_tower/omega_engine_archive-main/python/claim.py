"""
--- yaml
title: claim
file_name: claim.py
file_location: ~/anomalon/anomalon_kernel/domain/news/claim.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional

from sqlalchemy import Integer, String, Text, DateTime
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.orm import Mapped, mapped_column

from anomalon_kernel.domain.base import Base

class Claim(Base):
    __tablename__ = "claims"
    __table_args__ = {"schema": "news"}

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    site_scrape_url_id: Mapped[int] = mapped_column(Integer)
    claim_text: Mapped[str] = mapped_column(Text)
    claim_index: Mapped[int] = mapped_column(Integer)
    claim_type: Mapped[str] = mapped_column(String(50)) # factual, causal, predictive, normative, attribution
    source_role: Mapped[str] = mapped_column(String(50)) # body, headline, etc.
    speaker: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    evidence_fragments: Mapped[Optional[list]] = mapped_column(JSONB, nullable=True) # list of strings
    llm_model: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    prompt_version: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    def __repr__(self) -> str:
        return f"<Claim {self.id}: {self.claim_text[:20]}...>"

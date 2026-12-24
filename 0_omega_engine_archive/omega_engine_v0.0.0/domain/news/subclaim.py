"""
--- yaml
title: subclaim
file_name: subclaim.py
file_location: ~/anomalon/anomalon_kernel/domain/news/subclaim.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional

from sqlalchemy import Integer, String, Text, DateTime, ForeignKey
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.orm import Mapped, mapped_column, relationship

from anomalon_kernel.domain.base import Base
from anomalon_kernel.domain.news.claim import Claim

class Subclaim(Base):
    __tablename__ = "subclaims"
    __table_args__ = {"schema": "news"}

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    claim_id: Mapped[int] = mapped_column(ForeignKey("news.claims.id"), nullable=False)
    
    subclaim_type: Mapped[str] = mapped_column(String(50)) # factual, interpretive, framing
    subclaim_text: Mapped[str] = mapped_column(Text)
    subclaim_index: Mapped[int] = mapped_column(Integer)
    ambiguity_flags: Mapped[Optional[dict]] = mapped_column(JSONB, nullable=True)
    verification_category: Mapped[Optional[list]] = mapped_column(JSONB, nullable=True) # list of strings
    justification: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    
    llm_model: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    prompt_version: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    claim: Mapped["Claim"] = relationship("Claim", backref="subclaims")

    def __repr__(self) -> str:
        return f"<Subclaim {self.id}: {self.subclaim_text[:20]}...>"

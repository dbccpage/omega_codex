"""
--- yaml
title: claim_score
file_name: claim_score.py
file_location: ~/anomalon/anomalon_kernel/domain/news/claim_score.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from datetime import datetime
from typing import Optional

from sqlalchemy import Integer, String, Text, DateTime, Float, ForeignKey
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.orm import Mapped, mapped_column, relationship

from anomalon_kernel.domain.base import Base
from anomalon_kernel.domain.news.claim import Claim

class ClaimScore(Base):
    __tablename__ = "claim_scores"
    __table_args__ = {"schema": "news"}

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    claim_id: Mapped[int] = mapped_column(ForeignKey("news.claims.id"), nullable=False, unique=True) # One-to-one mostly, or One-to-Many?
    # Usually unique per claim per model run, but schema implies foreign key.
    
    bullshit_score: Mapped[float] = mapped_column(Float)
    component_scores: Mapped[Optional[dict]] = mapped_column(JSONB, nullable=True)
    evidence: Mapped[Optional[dict]] = mapped_column(JSONB, nullable=True)
    score_explanation: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    llm_model: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    prompt_version: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    created_at: Mapped[datetime] = mapped_column(DateTime, default=datetime.utcnow)

    claim: Mapped["Claim"] = relationship("Claim", backref="score")

    def __repr__(self) -> str:
        return f"<ClaimScore {self.id}: {self.bullshit_score}>"

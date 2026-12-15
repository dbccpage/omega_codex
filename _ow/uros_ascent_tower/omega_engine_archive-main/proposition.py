"""
--- yaml
title: proposition
file_name: proposition.py
file_location: ~/anomalon/anomalon_kernel/domain/primitives/proposition.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

from datetime import datetime
from typing import Any, Dict, List, Optional

from pydantic import BaseModel, Field


class CanonicalInternalRepresentation(BaseModel):
    """
    Lambda 126: Canonical Internal Representation (CIR).
    
    The topological invariant extracted from a raw HTML "Fiber" (Tier 0).
    It separates Semantic Signal (Content) from Syntactic Noise (HTML).
    """
    # --- The Signal (Semantic Content) ---
    semantic_body: str = Field(..., description="The pure semantic text, stripped of HTML noise.")
    title: str
    authors: List[str] = Field(default_factory=list)
    publish_date: Optional[datetime] = None
    language: str = "en"
    keywords: List[str] = Field(default_factory=list)

    # --- The Context (Metadata) ---
    source_url: str
    extraction_method: str
    extraction_version: str
    extraction_timestamp: datetime = Field(default_factory=datetime.utcnow)

    # --- The Metrics (Lambda 126) ---
    html_efficiency_score: float = Field(..., description="Lambda 126: Ratio of Signal (Text) to Noise (HTML).")
    original_html_len: int
    extracted_text_len: int

    # --- Raw Metadata (Adjunction Source) ---
    raw_tags: Dict[str, Any] = Field(default_factory=dict)  # Any required: arbitrary HTML metadata tags
    raw_kvp: Dict[str, Any] = Field(default_factory=dict)  # Any required: arbitrary HTML key-value pairs

    class Config:
        arbitrary_types_allowed = True

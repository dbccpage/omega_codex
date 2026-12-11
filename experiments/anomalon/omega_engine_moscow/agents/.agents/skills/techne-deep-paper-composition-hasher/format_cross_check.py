from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field
from .alignment_status import AlignmentStatus


class FormatCrossCheck(BaseModel):
    """Cross-format alignment receipt between Markdown, TeX, and PDF."""

    model_config = ConfigDict(frozen=True)
    item_uuid: UUID = Field(description="UUID of checked formula or claim")
    item_type: str = Field(description="'formula' | 'claim' | 'line'")
    md_sha256: Optional[str] = Field(default=None, description="MD representation hash")
    tex_sha256: Optional[str] = Field(default=None, description="TeX representation hash")
    pdf_matched: bool = Field(default=False, description="Whether located in PDF")
    status: AlignmentStatus = Field(description="Alignment verdict")
    drift_notes: Optional[str] = Field(
        default=None, description="Detailed explanation if drift detected"
    )

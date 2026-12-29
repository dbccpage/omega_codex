from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field


class LocationAnchor(BaseModel):
    """Precise source location coordinates."""

    model_config = ConfigDict(frozen=True)
    file_type: str = Field(description="Format indicator: md, tex, etc.")
    file_path: str = Field(description="Relative path to file")
    start_line: int = Field(ge=1, description="1-indexed start line")
    end_line: int = Field(ge=1, description="1-indexed end line")
    start_char: Optional[int] = Field(default=None, description="Character column offset")
    end_char: Optional[int] = Field(default=None, description="Character column offset")
    start_byte_offset: Optional[int] = Field(
        default=None, ge=0, description="0-indexed UTF-8 start byte offset"
    )
    end_byte_offset: Optional[int] = Field(
        default=None, ge=0, description="0-indexed UTF-8 end byte offset"
    )
    location_sha256: Optional[str] = Field(
        default=None, description="SHA-256 of file:lines:bytes:content_hash"
    )
    environment: Optional[str] = Field(default=None, description="TeX or MD environment name")

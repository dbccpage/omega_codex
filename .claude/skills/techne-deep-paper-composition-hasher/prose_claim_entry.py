from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field
from .claim_type import ClaimType
from .location_anchor import LocationAnchor
from .pdf_location_anchor import PdfLocationAnchor


class ProseClaimEntry(BaseModel):
    """Exhaustive typing of a formal prose claim (Theorem, Proposition, etc.)."""

    model_config = ConfigDict(frozen=True)
    uuid: UUID = Field(description="Deterministic UUIDv5 of the claim")
    claim_type: ClaimType = Field(description="Type of epistemic assertion")
    label: str = Field(description="Canonical label, e.g. 'Theorem 5.1' or 'Proposition E.6'")
    title: Optional[str] = Field(default=None, description="Descriptive title of claim")
    statement_text: str = Field(description="Complete text of claim statement")
    normalized_text: str = Field(description="Whitespace/punctuation normalized text")
    sha256_statement: str = Field(description="SHA-256 hex digest of statement_text")
    md_location: Optional[LocationAnchor] = Field(default=None, description="Anchor in Markdown")
    tex_location: Optional[LocationAnchor] = Field(default=None, description="Anchor in TeX")
    pdf_location: Optional[PdfLocationAnchor] = Field(default=None, description="Anchor in PDF")
    referenced_formula_uuids: List[UUID] = Field(
        default_factory=list, description="UUIDs of embedded formulas"
    )
    claim_ledger_id: Optional[str] = Field(
        default=None, description="Registered ID in claim ledger (e.g. V1)"
    )
    code_bindings: List[str] = Field(
        default_factory=list, description="Python implementation anchors in code/"
    )
    lean_bindings: List[str] = Field(
        default_factory=list, description="Lean 4 proof anchors in lean4/"
    )
    claim_hygiene_flags: List[str] = Field(
        default_factory=list, description="Detected hygiene warnings/violations"
    )

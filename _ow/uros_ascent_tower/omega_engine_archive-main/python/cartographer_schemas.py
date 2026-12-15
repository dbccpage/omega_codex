"""
--- yaml
title: cartographer_schemas
file_name: cartographer_schemas.py
file_location: ~/anomalon/anomalon_kernel/application/services/schemas/cartographer_schemas.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Cartographer AUDIT phase schemas for Diamond Press pipeline.
"""

from __future__ import annotations

from pydantic import BaseModel, ConfigDict, Field


class CongruenceCheck(BaseModel):
    """Single congruence check result."""

    model_config = ConfigDict(frozen=True)

    claim: str
    verified: bool
    confidence: float = Field(ge=0.0, le=1.0)
    evidence_reference: str
    drift_detected: bool = False


class CartographerInput(BaseModel):
    """Input to the Cartographer AUDIT phase."""

    model_config = ConfigDict(frozen=True)

    claims: list[str] = Field(min_length=1)
    evidence: list[str] = Field(default_factory=list)
    code_artifact: str
    original_spec: str


class CartographerOutput(BaseModel):
    """Output from the Cartographer AUDIT phase."""

    model_config = ConfigDict(frozen=True)

    congruence_score: float = Field(ge=0.0, le=1.0)
    checks: list[CongruenceCheck]
    invariants_broken: list[str] = Field(default_factory=list)
    magic_gaps: list[str] = Field(default_factory=list)
    passed: bool
    semiotic_drift_score: float = Field(ge=0.0, le=1.0, default=0.0)

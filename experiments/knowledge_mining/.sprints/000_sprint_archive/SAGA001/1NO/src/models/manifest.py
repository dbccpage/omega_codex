# src/models/manifest.py
from __future__ import annotations

from typing import List, Literal
from uuid import UUID, uuid4

from pydantic import BaseModel, Field, field_validator


class GoalHash(str):
    """SHA-256 hex digest of a goal description."""
    @classmethod
    def from_text(cls, txt: str) -> "GoalHash":
        import hashlib
        return cls(hashlib.sha256(txt.encode()).hexdigest())

class LambdaID(str):
    """Deterministic identifier for a Lambda (e.g. “hardening:diamond:recursive”)."""

class PolicyID(str):
    """Reference to a governance policy (e.g. “no-lemon-uow”)."""

class Manifest(BaseModel):
    sprint_id: UUID = Field(default_factory=uuid4, description="Globally unique sprint identifier")
    version: Literal["0.1"] = "0.1"
    goals: List[GoalHash] = Field(..., description="Hash of each high-level goal")
    lambdas: List[LambdaID] = Field(..., description="All Lambda functions that may be invoked")
    constraints: List[PolicyID] = Field(default_factory=list, description="Policy IDs that must be enforced")
    merkle_root: str | None = Field(default=None, description="Root of the batched Merkle tree (filled after signing)")

    @field_validator("lambdas")
    @classmethod
    def unique_lambdas(cls, v):
        if len(set(v)) != len(v):
            raise ValueError("Duplicate LambdaIDs are not allowed")
        return v

    @field_validator("constraints")
    @classmethod
    def known_constraints(cls, v):
        # In a real system you would cross-check against a Policy Registry
        return v

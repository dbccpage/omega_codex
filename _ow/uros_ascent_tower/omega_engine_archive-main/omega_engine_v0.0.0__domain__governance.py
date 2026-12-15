"""
--- yaml
title: governance_models
file_name: governance.py
file_location: anomalon_kernel/domain/models/governance.py
status: Crystallized
invariance_level: Tier 5
logic_system: Infinite-Omega
substrate: Python
description: Ontology for System-of-Systems Governance (Tears, Orders, Witnesses).
---
"""
from typing import List
from enum import Enum
from pydantic import BaseModel, Field
from .constants import LOG_ERROR, LOG_WARN, LOG_INFO

class TearType(str, Enum):
    PHANTOM = "Phantom API"
    TYPE_SPACE = "Type-Space Violation"
    REGISTRY_DRIFT = "Registry Drift"

class Severity(str, Enum):
    CRITICAL = "CRITICAL"
    HIGH = "HIGH"
    MEDIUM = "MEDIUM"
    LOW = "LOW"

class TopologicalTear(BaseModel):
    """
    Represents a breach in the Ruliad/Repository consistency.
    """
    tear_type: TearType = Field(..., description="Nature of the topological defect")
    location: str
    severity: Severity = Field(default=Severity.CRITICAL)
    evidence: str

class OmegaOrder(BaseModel):
    """
    A directive to repair the manifold.
    """
    target: str
    directive: str
    rationale: str
    primitive_id: str = Field(default="Λ901", description="Source primitive ID")

class OmegaWitness(BaseModel):
    """
    The output artifact structure for SAGA-006 etc.
    Triangulates Hardness (0-10), Tears, and Orders.
    """
    hardness_score: int
    tears: List[TopologicalTear]
    orders: List[OmegaOrder]
    witness_narrative: str

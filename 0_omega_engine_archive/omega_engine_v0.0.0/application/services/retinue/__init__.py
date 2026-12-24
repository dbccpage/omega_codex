"""
--- yaml
title: retinue
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

RETINUE ENGINE: LIVE ADVERSARIAL CODE AUDIT
=============================================

Orchestrates Woland's 10-character retinue as LLM-powered agents
against the codebase, routes each character to the right backend,
streams dialogue live, and compiles into a Bulgakov-style novella.
"""

from .lambda_synthesizer import SynthesisResult, synthesize_lambdas
from .orchestrator import RetinueOrchestrator
from .types import (
    AuditSession,
    AuditTarget,
    CharacterTurn,
    DistillationRecord,
    Escalation,
)

__all__ = [
    "AuditSession",
    "AuditTarget",
    "CharacterTurn",
    "DistillationRecord",
    "Escalation",
    "RetinueOrchestrator",
    "SynthesisResult",
    "synthesize_lambdas",
]

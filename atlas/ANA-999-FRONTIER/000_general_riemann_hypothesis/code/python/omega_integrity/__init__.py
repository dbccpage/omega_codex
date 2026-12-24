"""OMEGA-RESEARCH-INTEGRITY-1 — reusable research integrity kernel (RH as first fixture).

AuthorityEffect: None.
Promote later to omega_engine_operations/research_integrity when Ω5 lands.

Enforcement ceiling: GATE_LIBRARY_IMPLEMENTED_PARTIAL — SPOE rh_execute.py is
fail-closed; legacy direct exp_*.py remains not fully enforced.
"""

from .authority_gate import (
    AuthorityGate,
    AuthorityLoadError,
    Terminal,
    check_integrity_allowed,
    check_rh_derivation_allowed,
    gate_from_playpen,
    load_operator_authority,
)
from .receipt_dag import (
    Assessment,
    RawReceipt,
    ReceiptMismatch,
    bind_assessment,
    deep_freeze,
    verify_assessment_chain,
)
from .semantic_contract import (
    OperatorType,
    SemanticContract,
    SemanticInvariantFailed,
    TopologyEmbeddingWitness,
    validate_contract,
)

__all__ = [
    "Assessment",
    "AuthorityGate",
    "AuthorityLoadError",
    "OperatorType",
    "RawReceipt",
    "ReceiptMismatch",
    "SemanticContract",
    "SemanticInvariantFailed",
    "Terminal",
    "TopologyEmbeddingWitness",
    "bind_assessment",
    "check_integrity_allowed",
    "check_rh_derivation_allowed",
    "deep_freeze",
    "gate_from_playpen",
    "load_operator_authority",
    "validate_contract",
    "verify_assessment_chain",
]

"""Standalone Calculi (Wave 5) package for Witnessed Difference Programme.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from .prime_triad_router import (
    TerminalControlState,
    LossLedger,
    PrimeTriadReceipt,
    PrimeTriadRouter,
    route_packet,
)
from .dual_witness_lps import (
    DualWitnessCertificate,
    solve_exact_primal_dual_lp,
    verify_dual_witness_certificate,
)
from .receipt_verifiers import (
    ReceiptVerificationReport,
    verify_payload_digest,
    verify_lean_receipt_json,
)
from .axiom_auditor import (
    AxiomAuditReport,
    audit_lean_axiom_file,
    audit_all_wdp_axioms,
)

__all__ = [
    "TerminalControlState",
    "LossLedger",
    "PrimeTriadReceipt",
    "PrimeTriadRouter",
    "route_packet",
    "DualWitnessCertificate",
    "solve_exact_primal_dual_lp",
    "verify_dual_witness_certificate",
    "ReceiptVerificationReport",
    "verify_payload_digest",
    "verify_lean_receipt_json",
    "AxiomAuditReport",
    "audit_lean_axiom_file",
    "audit_all_wdp_axioms",
]

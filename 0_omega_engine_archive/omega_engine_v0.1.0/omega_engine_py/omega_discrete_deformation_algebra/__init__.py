"""Discrete Deformation Algebra (DDA) and Algorithm Prime package.

AuthorityEffect: None throughout.
Path: ``008_engine_runtime/_demos/omega_discreate_deformation_algebra/``
"""

from omega_homology.finite_cochain_complex import (
    COEFFICIENT_DOMAIN,
    FiniteCochainComplex,
    Matrix,
    Scalar,
    Vector,
    coerce_vector,
)
from .types import (
    DiagnosticClass,
    RoutingTerminal,
    ExtensionStatus,
    AuthorityStatus,
    DdaLetter,
    DdaStepReceipt,
    CohomologicalStatus,
)

from .axis_adapter import (
    AliasAdapterRefusal,
    SUPPORTED_AXES,
    alias_table,
    known_axes_for,
    resolve_alias,
)
from .dda import DdaTraceEngine
from .cochain import CoboundaryComplex, square_zero_check, residual_verdict
from omega_contracts import (
    ProposalEnvelope,
    FidelityPacket,
    ObstructionDescentPacket,
    CochainComplexData,
    assert_packet_type_separation,
)


from .pfp import PfpFrontendEngine, false_green_blocked
from .lce import LceEngine, ContextExtensionRequest, LicensedContextExtension
from .oeprmalg0 import Oeprmalg0Packet, run_oeprmalg0, SLOT_ORDER

# Deprecated spellings kept per ADR-009. Same objects, not subclasses/wrappers.
Prime000Packet = Oeprmalg0Packet
run_prime000 = run_oeprmalg0
from .round9 import (
    DiagnosticFamily,
    SourceLocus,
    DiagnosticResidualPacket,
    validate_diagnostic_packet,
    LossLedger,
    LossEntry,
    LossMonotonicityViolationError,
    GlobalRunEnvelope,
    ReentryReceipt,
    execute_coda_reentry,
    ReentryLaunderingError,
)
from .rabbit_intake import (
    RabbitIntakePipeline,
    IntakeTrace,
    IntakeTraceEntry,
    RABBIT_PROMPT,
)
from .receipt_emission import (
    GtlaReceiptEmission,
    ReceiptEmissionRefusal,
    adapter_declaration,
    derive_step_axes,
    emit_gtla_receipt,
)
from .tower_boundary import (
    GtocCut,
    ImportLedger,
    ImportLedgerEntry,
    GtfocTerminalClass,
    GtfdaDescentPacket,
    validate_gtfda_authority,
    validate_prime000_declaration_order,
    validate_gtfoc_exact_repair_isolation,
    classify_gtfoc_trichotomy,
    validate_gtla_summary_compression,
    validate_gtla_summary_compression_multiset,
    validate_gtmur_target_authority,
    validate_gtta_terminal_disjointness,
)


__version__ = "0.2.0"
__all__ = [
    "COEFFICIENT_DOMAIN",
    "FiniteCochainComplex",
    "Matrix",
    "Scalar",
    "Vector",
    "coerce_vector",
    "DiagnosticClass",
    "RoutingTerminal",
    "ExtensionStatus",
    "AuthorityStatus",
    "DdaLetter",
    "DdaStepReceipt",
    "CohomologicalStatus",
    "AliasAdapterRefusal",
    "SUPPORTED_AXES",
    "alias_table",
    "known_axes_for",
    "resolve_alias",
    "DdaTraceEngine",
    "CoboundaryComplex",
    "square_zero_check",
    "residual_verdict",
    "ProposalEnvelope",
    "FidelityPacket",
    "ObstructionDescentPacket",
    "CochainComplexData",
    "PfpFrontendEngine",
    "false_green_blocked",
    "LceEngine",
    "ContextExtensionRequest",
    "LicensedContextExtension",
    "Oeprmalg0Packet",
    "run_oeprmalg0",
    "Prime000Packet",
    "run_prime000",
    "SLOT_ORDER",
    "DiagnosticFamily",
    "SourceLocus",
    "DiagnosticResidualPacket",
    "validate_diagnostic_packet",
    "LossLedger",
    "LossEntry",
    "LossMonotonicityViolationError",
    "GlobalRunEnvelope",
    "ReentryReceipt",
    "execute_coda_reentry",
    "ReentryLaunderingError",
    "RabbitIntakePipeline",
    "IntakeTrace",
    "IntakeTraceEntry",
    "RABBIT_PROMPT",
    "GtlaReceiptEmission",
    "ReceiptEmissionRefusal",
    "adapter_declaration",
    "derive_step_axes",
    "emit_gtla_receipt",
    "GtocCut",
    "ImportLedger",
    "ImportLedgerEntry",
    "GtfocTerminalClass",
    "GtfdaDescentPacket",
    "validate_gtfda_authority",
    "validate_prime000_declaration_order",
    "validate_gtfoc_exact_repair_isolation",
    "classify_gtfoc_trichotomy",
    "validate_gtla_summary_compression",
    "validate_gtla_summary_compression_multiset",
    "validate_gtmur_target_authority",
    "validate_gtta_terminal_disjointness",
]

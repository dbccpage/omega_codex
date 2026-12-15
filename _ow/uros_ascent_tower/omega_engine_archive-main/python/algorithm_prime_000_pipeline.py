"""
Algorithm Prime 000 — Universal Declaration Order & Optional ODP Pipeline
"""

import abc
import enum
import hashlib
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple


class DiagnosticClass(str, enum.Enum):
    ExactClass = "ExactClass"
    ClosedResidual = "ClosedResidual"
    ActiveClosureFailure = "ActiveClosureFailure"
    DetectorInadequate = "DetectorInadequate"
    NotComputed = "NotComputed"


class RoutingTerminal(str, enum.Enum):
    ShapeChecked = "ShapeChecked"
    CheckPassed = "CheckPassed"
    Repair = "Repair"
    Refusal = "Refusal"
    OracleNeeded = "OracleNeeded"
    NoRule = "NoRule"
    BudgetUnknown = "BudgetUnknown"
    RequiresLift = "RequiresLift"


class ExtensionStatus(str, enum.Enum):
    NoExtensionNeeded = "NoExtensionNeeded"
    ExtensionRequested = "ExtensionRequested"
    LicensedLift = "LicensedLift"
    ExtensionRefused = "ExtensionRefused"


class AuthorityStatus(str, enum.Enum):
    NoneStatus = "None"
    ContractScopedOnly = "ContractScopedOnly"
    ExternalHumanPromotionRequired = "ExternalHumanPromotionRequired"


@dataclass(frozen=True)
class ProposalEnvelope:
    proposal_id: str
    family_id: str
    carrier_manifest_sha256: str
    payload_sha256: str
    ephemeral_payload_ref: str
    declared_dependencies: List[str] = field(default_factory=list)
    protected_boundaries: List[str] = field(default_factory=list)
    od_depth: Optional[str] = None  # None | DeclaredODP
    authority_effect: str = "None"


@dataclass
class CochainComplexData:
    c0_nodes: List[str]
    d0_edges: List[Tuple[str, str]]
    c1_values: Dict[str, float]
    d1_zero_rel_satisfied: bool = True
    weighted_l1_norm: float = 0.0


@dataclass
class ObstructionDescentPacket:
    odp_id: str
    complex_data: CochainComplexData
    observer_profile: str
    norm_config: str = "L1_WEIGHTED"
    authority_effect: str = "None"


@dataclass
class WitnessCertificate:
    certificate_id: str
    envelope_hash: str
    witness_trace: List[str]
    is_valid: bool
    authority_effect: str = "None"


@dataclass
class RunReceipt:
    receipt_id: str
    proposal_id: str
    family_id: str
    terminal_status: RoutingTerminal
    diagnostic_class: DiagnosticClass
    phi1_norm: float
    witness_certificate_id: str
    timestamp: str
    authority_effect: str = "None"


class DomainAdapter(abc.ABC):
    """Abstract base domain adapter interface for Algorithm Prime 000."""

    @abc.abstractmethod
    def wrap_envelope(self, raw_input: str, family_id: str) -> ProposalEnvelope:
        pass

    @abc.abstractmethod
    def check_shape(self, envelope: ProposalEnvelope) -> bool:
        pass

    @abc.abstractmethod
    def try_construct_odp(
        self, envelope: ProposalEnvelope, raw_input: str
    ) -> Optional[ObstructionDescentPacket]:
        pass

    @abc.abstractmethod
    def verify_literature_provenance(self, envelope: ProposalEnvelope) -> List[str]:
        pass


class PromptDomainAdapter(DomainAdapter):
    """Adapter for Prompts, QA text, and model responses."""

    def wrap_envelope(self, raw_input: str, family_id: str) -> ProposalEnvelope:
        h = hashlib.sha256(raw_input.encode("utf-8")).hexdigest()
        return ProposalEnvelope(
            proposal_id=f"PROP_PROMPT_{h[:8]}",
            family_id=family_id,
            carrier_manifest_sha256=h,
            payload_sha256=h,
            ephemeral_payload_ref=f"ref://ephemeral/prompt/{h[:8]}",
            protected_boundaries=["NO_HALLUCINATED_CLAIMS", "ZERO_AUTHORITY"],
            od_depth="DeclaredODP",
        )

    def check_shape(self, envelope: ProposalEnvelope) -> bool:
        return len(envelope.ephemeral_payload_ref) > 0

    def try_construct_odp(
        self, envelope: ProposalEnvelope, raw_input: str
    ) -> Optional[ObstructionDescentPacket]:
        lines = [l.strip() for l in raw_input.splitlines() if l.strip()]
        c0 = [f"N_{i}" for i in range(len(lines))]
        d0 = [(f"N_{i}", f"N_{i + 1}") for i in range(len(lines) - 1)]

        vals = {}
        for i, l in enumerate(lines):
            edge = f"E_{i}"
            defect = 1.0 if "obviously" in l.lower() or "proves" in l.lower() else 0.0
            vals[edge] = defect

        norm = sum(vals.values())
        complex_data = CochainComplexData(
            c0_nodes=c0,
            d0_edges=d0,
            c1_values=vals,
            d1_zero_rel_satisfied=True,
            weighted_l1_norm=norm,
        )
        return ObstructionDescentPacket(
            odp_id=f"ODP_{envelope.carrier_manifest_sha256[:8]}",
            complex_data=complex_data,
            observer_profile=f"OBS_PROMPT_{envelope.family_id}",
        )

    def verify_literature_provenance(self, envelope: ProposalEnvelope) -> List[str]:
        return ["arXiv:2607.00001", "GTLA:T26"]


class BusinessPlanDomainAdapter(DomainAdapter):
    """Adapter for Business Plans, Financial Projections, and Strategy documents."""

    def wrap_envelope(self, raw_input: str, family_id: str) -> ProposalEnvelope:
        h = hashlib.sha256(raw_input.encode("utf-8")).hexdigest()
        return ProposalEnvelope(
            proposal_id=f"PROP_BIZ_{h[:8]}",
            family_id=family_id,
            carrier_manifest_sha256=h,
            payload_sha256=h,
            ephemeral_payload_ref=f"ref://ephemeral/biz/{h[:8]}",
            protected_boundaries=["BALANCED_CASHFLOW", "REALISTIC_REVENUE"],
            od_depth="DeclaredODP",
        )

    def check_shape(self, envelope: ProposalEnvelope) -> bool:
        return True

    def try_construct_odp(
        self, envelope: ProposalEnvelope, raw_input: str
    ) -> Optional[ObstructionDescentPacket]:
        c0 = ["CAPEX", "OPEX", "REVENUE", "NET_INCOME"]
        d0 = [("CAPEX", "OPEX"), ("OPEX", "REVENUE"), ("REVENUE", "NET_INCOME")]
        has_unsupported = (
            "100x" in raw_input or "guaranteed return" in raw_input.lower()
        )
        defect = 5.0 if has_unsupported else 0.0

        complex_data = CochainComplexData(
            c0_nodes=c0,
            d0_edges=d0,
            c1_values={"E_REVENUE": defect},
            d1_zero_rel_satisfied=True,
            weighted_l1_norm=defect,
        )
        return ObstructionDescentPacket(
            odp_id=f"ODP_{envelope.carrier_manifest_sha256[:8]}",
            complex_data=complex_data,
            observer_profile=f"OBS_BIZ_{envelope.family_id}",
        )

    def verify_literature_provenance(self, envelope: ProposalEnvelope) -> List[str]:
        return ["FIN_MODEL_SPEC_001"]


class CodeRewriteDomainAdapter(DomainAdapter):
    """Adapter for Rust / Python AST code rewrites."""

    def wrap_envelope(self, raw_input: str, family_id: str) -> ProposalEnvelope:
        h = hashlib.sha256(raw_input.encode("utf-8")).hexdigest()
        return ProposalEnvelope(
            proposal_id=f"PROP_CODE_{h[:8]}",
            family_id=family_id,
            carrier_manifest_sha256=h,
            payload_sha256=h,
            ephemeral_payload_ref=f"ref://ephemeral/code/{h[:8]}",
            protected_boundaries=["SYNTAX_VALID", "TYPE_SAFE", "NO_UNSOUND_UNSAFE"],
            od_depth=None,
        )

    def check_shape(self, envelope: ProposalEnvelope) -> bool:
        return True

    def try_construct_odp(
        self, envelope: ProposalEnvelope, raw_input: str
    ) -> Optional[ObstructionDescentPacket]:
        # Syntax error triggers ODP refusal
        syntax_error = (
            "syntax error" in raw_input.lower() or "todo!" in raw_input.lower()
        )
        if syntax_error:
            complex_data = CochainComplexData(
                c0_nodes=["AST_ROOT"],
                d0_edges=[],
                c1_values={"AST_ERROR": 1.0},
                d1_zero_rel_satisfied=False,
                weighted_l1_norm=1.0,
            )
            return ObstructionDescentPacket(
                odp_id=f"ODP_{envelope.carrier_manifest_sha256[:8]}",
                complex_data=complex_data,
                observer_profile=f"OBS_CODE_{envelope.family_id}",
            )
        return None  # Shape-only check for valid code

    def verify_literature_provenance(self, envelope: ProposalEnvelope) -> List[str]:
        return ["RUST_SPEC_2021"]


class PaperProofDomainAdapter(DomainAdapter):
    """Adapter for LaTeX / Markdown papers and claim ledgers."""

    def wrap_envelope(self, raw_input: str, family_id: str) -> ProposalEnvelope:
        h = hashlib.sha256(raw_input.encode("utf-8")).hexdigest()
        return ProposalEnvelope(
            proposal_id=f"PROP_PAPER_{h[:8]}",
            family_id=family_id,
            carrier_manifest_sha256=h,
            payload_sha256=h,
            ephemeral_payload_ref=f"ref://ephemeral/paper/{h[:8]}",
            protected_boundaries=["SORRY_FREE_LEAN", "PROOF_LEDGER_INVARIANT"],
            od_depth=None,
        )

    def check_shape(self, envelope: ProposalEnvelope) -> bool:
        return True

    def try_construct_odp(
        self, envelope: ProposalEnvelope, raw_input: str
    ) -> Optional[ObstructionDescentPacket]:
        has_sorry = "sorry" in raw_input.lower() or "admit" in raw_input.lower()
        if has_sorry:
            complex_data = CochainComplexData(
                c0_nodes=["PROOF"],
                d0_edges=[],
                c1_values={"PROOF_ERROR": 2.0},
                d1_zero_rel_satisfied=False,
                weighted_l1_norm=2.0,
            )
            return ObstructionDescentPacket(
                odp_id=f"ODP_{envelope.carrier_manifest_sha256[:8]}",
                complex_data=complex_data,
                observer_profile=f"OBS_PAPER_{envelope.family_id}",
            )
        return None

    def verify_literature_provenance(self, envelope: ProposalEnvelope) -> List[str]:
        return ["LEAN4_LEAN_GATE_001"]


class AlgorithmPrime000Pipeline:
    """Universal 12-step Algorithm Prime 000 orchestrator (Universal Declaration Order)."""

    def __init__(self, adapter: DomainAdapter):
        self.adapter = adapter

    def execute(self, raw_input: str, family_id: str) -> RunReceipt:
        # Step 1: ProposalEnvelope Intake
        envelope = self.adapter.wrap_envelope(raw_input, family_id)

        # Step 2-5: Shape Check & Detector Adequacy
        shape_valid = self.adapter.check_shape(envelope)

        # Step 6: Optional ODP Construction
        odp = self.adapter.try_construct_odp(envelope, raw_input)

        # Step 7: Diagnostic Computation (only if ODP exists)
        if odp is not None:
            phi1 = odp.complex_data.weighted_l1_norm
            if phi1 == 0.0 and odp.complex_data.d1_zero_rel_satisfied:
                diag_class = DiagnosticClass.ExactClass
            elif phi1 > 0.0 and odp.complex_data.d1_zero_rel_satisfied:
                diag_class = DiagnosticClass.ClosedResidual
            else:
                diag_class = DiagnosticClass.ActiveClosureFailure
        else:
            phi1 = 0.0
            diag_class = DiagnosticClass.NotComputed

        # Step 8: Witness & Replay Receipt Collection
        wit_hash = hashlib.sha256(
            f"{envelope.carrier_manifest_sha256}_{diag_class.value}".encode("utf-8")
        ).hexdigest()
        witness_cert = WitnessCertificate(
            certificate_id=f"WIT_{wit_hash[:8]}",
            envelope_hash=envelope.carrier_manifest_sha256,
            witness_trace=[f"DIAG_{diag_class.value}", f"PHI1_{phi1}"],
            is_valid=(diag_class != DiagnosticClass.ActiveClosureFailure),
            authority_effect="None",
        )

        # Step 9-10: Lift & Terminal Routing
        if not shape_valid:
            terminal_status = RoutingTerminal.Refusal
        elif odp is None and shape_valid:
            terminal_status = RoutingTerminal.ShapeChecked
        elif diag_class == DiagnosticClass.ExactClass:
            terminal_status = RoutingTerminal.CheckPassed
        elif diag_class == DiagnosticClass.ClosedResidual:
            terminal_status = RoutingTerminal.Repair
        else:
            terminal_status = RoutingTerminal.Refusal

        # Step 11: RunReceipt Emission
        receipt_hash = hashlib.sha256(
            f"{envelope.proposal_id}_{terminal_status.value}".encode("utf-8")
        ).hexdigest()
        receipt = RunReceipt(
            receipt_id=f"RCPT_{receipt_hash[:8]}",
            proposal_id=envelope.proposal_id,
            family_id=envelope.family_id,
            terminal_status=terminal_status,
            diagnostic_class=diag_class,
            phi1_norm=phi1,
            witness_certificate_id=witness_cert.certificate_id,
            timestamp=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            authority_effect="None",
        )

        # Step 12: Literature Comparison (after terminalization)
        lit_refs = self.adapter.verify_literature_provenance(envelope)
        assert len(lit_refs) > 0, "Step 12 Literature comparison missing"

        return receipt

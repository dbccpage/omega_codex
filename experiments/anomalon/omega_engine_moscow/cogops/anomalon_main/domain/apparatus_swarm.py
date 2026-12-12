"""Apparatus Swarm campaign orchestration and audit receipt models.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
Coordinates the CCRIC Apparatus swarms against code, tests, and council personas.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class CampaignStatus(str, Enum):
    """Lifecycle state of an Ooutwire Apparatus cognitive stress campaign."""

    STAGED = "staged"
    PERTURBATION_INJECTED = "perturbation_injected"
    IMMUNE_RESISTANCE_DETECTED = "immune_resistance_detected"
    ANTIBODY_MINTED = "antibody_minted"
    CONTAINMENT_FREEZE = "containment_freeze"


class CampaignTargetKind(str, Enum):
    """The type of internal target examined by the apparatus."""

    COUNCIL_MEMBER = "council_member"
    CODE_MODULE = "code_module"
    TEST_SUITE = "test_suite"
    DELIBERATION_DAG = "deliberation_dag"


@dataclass(frozen=True, slots=True)
class ApparatusFinding:
    """An observed vulnerability, bias, or uncontracted assumption."""

    finding_id: str
    directorate: str
    bureau: str
    operative: str
    exploit_pattern_id: str
    exploit_pattern_name: str
    vulnerability_observed: str
    severity: str  # "LOW", "MEDIUM", "HIGH", "CRITICAL"


@dataclass(frozen=True, slots=True)
class CognitiveAntibody:
    """A hardened countermeasure mined from a defeated exploit sequence."""

    antibody_id: str
    exploit_pattern_id: str
    target_context: str
    countermeasure_ref: str
    immune_defense_vector: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("CognitiveAntibody AuthorityEffect must be None")


@dataclass(frozen=True, slots=True)
class ApparatusSwarmCampaign:
    """The immutable state and record of an apparatus swarm engagement."""

    campaign_id: str
    target_kind: CampaignTargetKind
    target_id: str
    lead_directorate: str
    lead_bureau: str
    lead_operative: str
    status: CampaignStatus
    findings: tuple[ApparatusFinding, ...]
    antibodies: tuple[CognitiveAntibody, ...]


@dataclass(frozen=True, slots=True)
class ApparatusSwarmReceiptV1:
    """Final, content-addressed audit receipt emitted by an apparatus bout."""

    receipt_id: str
    campaign: ApparatusSwarmCampaign
    sha256_digest: str
    script: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("ApparatusSwarmReceiptV1 AuthorityEffect must be None")

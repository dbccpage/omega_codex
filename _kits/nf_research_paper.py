"""Research Paper Relational Normal Form (nf.research.paper).

Canonical Locus: coda_atlas/_kits/nf_research_paper.py
AuthorityEffect: None.

Defines the relational normal form for all CODA research preprints and monographs,
eliminating structural ambiguity, preventing unverified LLM drift, and binding
every formula and claim to deterministic algebraic models and PFP prompt templates.
"""

from __future__ import annotations

import hashlib
import json
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Optional, Set
import yaml

from pydantic import BaseModel, ConfigDict, Field, field_validator, model_validator

from omega_engine_atlas.coda_atlas._kits.paper_header_schema import PaperHeader


class ClaimClass(str, Enum):
    """Categorical classification of paper claims."""
    THEOREM = "Theorem"
    LEMMA = "Lemma"
    PROPOSITION = "Proposition"
    COROLLARY = "Corollary"
    DEFINITION = "Definition"
    PROTOCOL = "Protocol specification"
    COUNTEREXAMPLE = "Counterexample"
    NON_CLAIM = "Non-claim"


class VerificationLevel(str, Enum):
    """Rigorous verification tier matching evidence levels."""
    F0_UNVERIFIED = "F0_unverified_conjecture"
    F1_CONSISTENT = "F1_internally_consistent"
    F2_STRUCTURAL = "F2_structurally_validated"
    F3_MECHANIZED = "F3_mechanically_verified"
    F4_INDEPENDENT = "F4_independently_reproduced"


class FormulaNode(BaseModel):
    """Relational representation of an individual mathematical expression."""
    model_config = ConfigDict(extra="forbid", frozen=True)

    uuid: str = Field(..., description="Deterministic UUIDv5 from formula content")
    latex_source: str = Field(..., min_length=1, description="Raw LaTeX formula string")
    formula_type: str = Field(..., description="inline or display")
    symbols: List[str] = Field(default_factory=list, description="Extracted mathematical symbol alphabet")
    sha256: str = Field(..., pattern=r"^[0-9a-f]{64}$", description="SHA-256 of normalized LaTeX")


class ClaimBinding(BaseModel):
    """Relational binding for a formal or empirical paper claim."""
    model_config = ConfigDict(extra="forbid", frozen=True)

    claim_id: str = Field(..., pattern=r"^[A-Z0-9_\-]+$", description="Canonical claim identifier (e.g. T1, L2)")
    claim_type: ClaimClass = Field(..., description="Mathematical category of claim")
    statement: str = Field(..., min_length=1, description="Exact prose statement of the claim")
    formula_uuids: List[str] = Field(default_factory=list, description="UUIDs of formulas defining this claim")
    verification_level: VerificationLevel = Field(..., description="Attested verification level")
    python_test_target: Optional[str] = Field(default=None, description="Path and function of python property test")
    lean4_theorem_target: Optional[str] = Field(default=None, description="Namespace and theorem name in Lean 4")
    status: str = Field(default="UNVERIFIED", description="Current status in claim ledger")


class SectionNode(BaseModel):
    """Structured hierarchical section in the research paper."""
    model_config = ConfigDict(extra="forbid", frozen=True)

    section_index: int = Field(..., ge=0, description="Sequential section order")
    heading: str = Field(..., min_length=1, description="Canonical section heading")
    subsections: List[str] = Field(default_factory=list, description="Subsection titles")
    formula_uuids: List[str] = Field(default_factory=list, description="Formulas scoped to this section")


class AbstractBlock(BaseModel):
    """Canonical paper abstract and impact declaration."""
    model_config = ConfigDict(extra="forbid", frozen=True)

    abstract_text: str = Field(..., min_length=10, description="Full abstract prose")
    why_a_researcher_should_care: str = Field(..., min_length=10, description="Explicit impact summary")


class AntibodyConstraint(BaseModel):
    """Mined anti-pattern or failure mode injected into derivation prompts."""
    model_config = ConfigDict(extra="forbid", frozen=True)

    antibody_id: str = Field(..., description="Unique anti-skill identifier")
    description: str = Field(..., description="Failure mode specification")
    falsification_pattern: str = Field(..., description="Regex or AST pattern detecting the failure")


class ResearchPaperNormalForm(BaseModel):
    """Normal Form representation of a CODA research paper.

    Serves as the deterministic schema for nf.research.paper.yaml, constraining
    prompt inputs and LLM outputs, and binding derivations directly to Lean 4 and Python.
    """
    model_config = ConfigDict(extra="forbid", frozen=True)

    schema_version: str = Field(default="coda.nf.research.paper.v1", description="Normal form version")
    header: PaperHeader = Field(..., description="Four-line centered monograph header")
    coda_layer: str = Field(..., description="CODA operational layer (e.g. FOC, FDA, CS_Q)")
    vocabulary_note: Optional[str] = Field(default=None, description="Optional vocabulary note blockquote")
    abstract: AbstractBlock = Field(..., description="Abstract and why a researcher should care")
    sections: List[SectionNode] = Field(default_factory=list, description="Section hierarchy")
    claims: List[ClaimBinding] = Field(default_factory=list, description="Formal claim register")
    formulas: List[FormulaNode] = Field(default_factory=list, description="Mathematical formula catalog")
    antibodies: List[AntibodyConstraint] = Field(default_factory=list, description="Injected negative antibodies")

    @model_validator(mode="after")
    def refuse_unresolved_bindings(self) -> ResearchPaperNormalForm:
        """Refuse dangling formula ids, empty-string digests, and unverified F3/F4 claims."""
        known = {node.uuid for node in self.formulas}
        for node in self.formulas:
            digest = hashlib.sha256(node.latex_source.encode("utf-8")).hexdigest()
            if node.sha256 != digest:
                raise ValueError(f"formula {node.uuid} sha256 is not the SHA-256 of latex_source")
        for section in self.sections:
            missing = [item for item in section.formula_uuids if item not in known]
            if missing:
                raise ValueError(
                    f"section {section.section_index} references unknown formula uuids: {missing}"
                )
        high = {VerificationLevel.F3_MECHANIZED, VerificationLevel.F4_INDEPENDENT}
        for claim in self.claims:
            missing = [item for item in claim.formula_uuids if item not in known]
            if missing:
                raise ValueError(f"claim {claim.claim_id} references unknown formula uuids: {missing}")
            verified_high = claim.status == "VERIFIED" and claim.verification_level in high
            has_target = bool(claim.python_test_target and claim.python_test_target.strip()) or bool(
                claim.lean4_theorem_target and claim.lean4_theorem_target.strip()
            )
            if verified_high and not has_target:
                raise ValueError(
                    f"claim {claim.claim_id} is VERIFIED at {claim.verification_level.value} without a target"
                )
        return self

    def to_yaml(self) -> str:
        """Serialize normal form to deterministic YAML."""
        data = self.model_dump(mode="json")
        return yaml.dump(data, sort_keys=False, allow_unicode=True)

    @classmethod
    def from_yaml(cls, yaml_content: str) -> ResearchPaperNormalForm:
        """Load and validate normal form from YAML string."""
        raw = yaml.safe_load(yaml_content)
        return cls(**raw)

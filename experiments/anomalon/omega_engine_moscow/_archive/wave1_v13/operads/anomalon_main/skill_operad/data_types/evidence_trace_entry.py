from __future__ import annotations

import json
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Annotated, Any, ClassVar, Dict, List, Literal, Optional, Union

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictFloat,
    StrictInt,
    StrictStr,
    field_validator,
    model_validator,
)
from .authority_effect import AuthorityEffect
from .operad_colour import OperadColour
from .residual_effect_kind import ResidualEffectKind
from .obstruction_class import ObstructionClass
from .meta_skill_status import MetaSkillStatus
from .operad_base_model import OperadBaseModel
from .operad_operation import OperadOperation
from .operad_identity_operation import OperadIdentityOperation
from .operad_signature import OperadSignature
from .composition import Composition
from .evidence_gate import EvidenceGate
from .synthesized_meta_skill import SynthesizedMetaSkill
from .composition_matrix import CompositionMatrix
from .agent_capability_slice import AgentCapabilitySlice
from .agent_capability_slices_manifest import AgentCapabilitySlicesManifest
from .obstruction_signature import ObstructionSignature
from .operand_provenance import OperandProvenance
from .operand_evidence import OperandEvidence
from .operand import Operand
from .operand_registry import OperandRegistry

class EvidenceTraceEntry(OperadBaseModel):
    """Evidence observation tracking Lyapunov potential Phi before and after skill execution."""
    skill_id: StrictStr = Field(description="Skill that was executed")
    run_id: StrictStr = Field(description="Execution run or experiment identifier")
    phi_before: Union[StrictFloat, StrictInt] = Field(description="Lyapunov potential before execution")
    phi_after: Union[StrictFloat, StrictInt] = Field(description="Lyapunov potential after execution")
    timestamp: StrictStr = Field(description="ISO 8601 execution timestamp")

    @property
    def is_contractive(self) -> bool:
        """Whether the transition strictly decreased the potential."""
        return self.phi_after < self.phi_before


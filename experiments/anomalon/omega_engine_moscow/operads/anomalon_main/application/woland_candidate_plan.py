from __future__ import annotations

"Fail-closed, non-symmetric OEWAS plan compilation for Woland.\n\nThis compiler checks a *declared* ordered boundary and binds the exact source\ndocuments. Its output is always a candidate: source text cannot self-admit and\nthis module does not impersonate an OEEIS admission or an executable plan.\n\nAuthorityEffect: None.\n"
import hashlib
import json
import re
from dataclasses import dataclass
from ..domain.entities.operation_v3 import OperationV3, PortSpecV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from ..domain.planar_substitution import OPERAD_COLOURS
from ..domain.value_objects.lifecycle_facets import (
    AdmissionFacet,
    DeclarationFacet,
    ExecutorBindingFacet,
    SchemaBindingFacet,
    ValidationFacet,
)
from .commands.compile_catalog import operation_content_digest
from .woland_candidate_plan_support import _SOURCE_PREFIX
from .woland_candidate_plan_support import _TYPED_SOURCE_PREFIX
from .woland_candidate_plan_support import _SOURCE_NAME
from .woland_candidate_plan_support import _CAPABILITY_NAME
from .woland_candidate_plan_support import _PROJECTED_SOURCE
from .woland_candidate_plan_support import _PROJECTION_PATH
from .woland_candidate_plan_support import _MAX_SOURCES
from .woland_candidate_plan_support import _MAX_TREE_NODES
from .woland_candidate_plan_support import _MAX_TREE_DEPTH
from .woland_candidate_plan_support import _MAX_INSTRUCTION_BYTES
from .plan_refusal import PlanRefusal
from .plan_node_v01 import PlanNodeV01
from .candidate_instruction_plan_v01 import CandidateInstructionPlanV01
from .woland_candidate_plan_support import port_contract
from .woland_candidate_plan_support import _bound_port
from .woland_candidate_plan_support import _check_operation
from .woland_candidate_plan_support import compile_candidate_plan
from .woland_candidate_plan_support import candidate_plan_material
from .woland_candidate_plan_support import _EXPORTS as __all__

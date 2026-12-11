from __future__ import annotations
import hashlib
import json
import re
from dataclasses import dataclass
from ..domain.entities.operation_v3 import PortSpecV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from .woland_candidate_plan import (
    _CAPABILITY_NAME,
    _MAX_INSTRUCTION_BYTES,
    _MAX_TREE_NODES,
    CandidateInstructionPlanV01,
    PlanNodeV01,
    PlanRefusal,
    _bound_port,
    compile_candidate_plan,
    port_contract,
)
from .woland_task_selection_support import (
    _DIGEST,
    _ID,
    _MAX_ROUTES,
    _canonical,
    select_candidate_plan,
    task_shape_digest,
)


@dataclass(frozen=True, slots=True)
class WolandCandidateRouteV01:
    route_id: str
    workload_profile_id: str
    workload_profile_digest: str
    domain_id: str
    documents: tuple[SkillDocumentV3, ...]
    root: PlanNodeV01
    projection: dict | None = None
    projection_path: str | None = None

    def __post_init__(self) -> None:
        for name in ("route_id", "workload_profile_id", "domain_id"):
            value = getattr(self, name)
            if type(value) is not str or _ID.fullmatch(value) is None:
                raise PlanRefusal("ROUTE_INVALID", name)
        if (
            type(self.workload_profile_digest) is not str
            or _DIGEST.fullmatch(self.workload_profile_digest) is None
        ):
            raise PlanRefusal("ROUTE_INVALID", "workload profile digest")
        if (
            type(self.documents) is not tuple
            or not self.documents
            or type(self.root) is not PlanNodeV01
        ):
            raise PlanRefusal("ROUTE_INVALID", self.route_id)

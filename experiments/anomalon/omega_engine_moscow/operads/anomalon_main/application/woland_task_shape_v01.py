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
class WolandTaskShapeV01:
    """Candidate task contract; its claimed domain/profile need external binding."""

    request_digest: str
    workload_profile_id: str
    workload_profile_digest: str
    domain_id: str
    inputs: tuple[PortSpecV3, ...]
    output: PortSpecV3
    required_operation_ids: frozenset[str] = frozenset()
    allowed_effects: frozenset[str] = frozenset()
    allowed_tool_refs: frozenset[str] = frozenset()
    max_nodes: int = 128
    max_instruction_bytes: int = 65536

    def __post_init__(self) -> None:
        if type(self.request_digest) is not str or _DIGEST.fullmatch(self.request_digest) is None:
            raise PlanRefusal("TASK_SHAPE_INVALID", "request digest")
        if (
            type(self.workload_profile_digest) is not str
            or _DIGEST.fullmatch(self.workload_profile_digest) is None
        ):
            raise PlanRefusal("TASK_SHAPE_INVALID", "workload profile digest")
        for name in ("workload_profile_id", "domain_id"):
            value = getattr(self, name)
            if type(value) is not str or _ID.fullmatch(value) is None:
                raise PlanRefusal("TASK_SHAPE_INVALID", name)
        if (
            type(self.inputs) is not tuple
            or any((type(port) is not PortSpecV3 or not _bound_port(port) for port in self.inputs))
            or type(self.output) is not PortSpecV3
            or (not _bound_port(self.output))
        ):
            raise PlanRefusal("TASK_SHAPE_INVALID", "input/output contracts")
        if type(self.required_operation_ids) is not frozenset or any(
            (
                type(value) is not str or _ID.fullmatch(value) is None
                for value in self.required_operation_ids
            )
        ):
            raise PlanRefusal("TASK_SHAPE_INVALID", "required_operation_ids")
        for name in ("allowed_effects", "allowed_tool_refs"):
            values = getattr(self, name)
            if type(values) is not frozenset or any(
                (
                    type(value) is not str or _CAPABILITY_NAME.fullmatch(value) is None
                    for value in values
                )
            ):
                raise PlanRefusal("TASK_SHAPE_INVALID", name)
        if (
            type(self.max_nodes) is not int
            or not 1 <= self.max_nodes <= _MAX_TREE_NODES
            or type(self.max_instruction_bytes) is not int
            or (not 1 <= self.max_instruction_bytes <= _MAX_INSTRUCTION_BYTES)
        ):
            raise PlanRefusal("TASK_SHAPE_INVALID", "node and text budgets")

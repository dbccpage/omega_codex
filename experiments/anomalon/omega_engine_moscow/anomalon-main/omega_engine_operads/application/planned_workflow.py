from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from ..domain.entities.operation_v3 import OperationV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from ..domain.entities.typed_workflow import (
    TypedWorkflowV1,
    WorkflowBindingV1,
    WorkflowInputV1,
    WorkflowNodeV1,
)
from ..domain.value_objects.planning import PlanSearchRequestV1
from .workflow_syntax import syntax_digest
from .commands.compile_catalog import operation_content_digest
from .typed_workflow_compiler import compile_typed_workflow
from .woland_candidate_plan import PlanRefusal, _check_operation, port_contract
from .workflow_planner_support import _workflow, plan_workflow


@dataclass(frozen=True)
class PlannedWorkflow:
    workflow: TypedWorkflowV1
    syntax_digest: str
    compiled: object

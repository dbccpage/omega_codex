from __future__ import annotations

import copy
import re
from collections.abc import Callable
from dataclasses import dataclass, replace
from omega_engine_operations.domain.rop.result import Err, Ok
from ..contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from ..contracts.typed_workflow_v1 import TypedWorkflowWireV1
from ..domain.entities.operation_v3 import OperationV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from ..domain.entities.typed_workflow import (
    TypedWorkflowV1,
    WorkflowBindingV1,
    WorkflowInputV1,
    WorkflowNodeV1,
)
from .commands.compile_catalog import operation_content_bytes, operation_content_digest
from .dtos.api_error_dto import ApiErrorDTO
from .dtos.workflow_edge_dto import WorkflowEdgeDTO
from .dtos.workflow_node_dto import WorkflowNodeDTO
from .dtos.workflow_validation_result_dto import WorkflowValidationResultDTO
from .queries.validate_workflows_query import ValidateWorkflowsQuery
from .woland_candidate_plan import (
    CandidateInstructionPlanV01,
    PlanNodeV01,
    PlanRefusal,
    compile_candidate_plan,
    port_contract,
)
from .typed_workflow_compiler_support import (
    _CODE,
    _bindings,
    _graph_query,
    _lower_tree,
    _native_report,
    _pinned_nodes,
    _report_order,
    _report_shape,
    _source_operations,
    _strings,
    _workflow_digest,
    _workflow_snapshot,
    compile_typed_workflow,
)


from ..domain.workflow_compile_refusal import WorkflowCompileRefusal

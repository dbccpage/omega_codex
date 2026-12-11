from __future__ import annotations

from pydantic import BaseModel, Field, field_validator
from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)
from .workflow_edge_wire import WorkflowEdgeWire
from .workflow_node_wire import WorkflowNodeWire


class ValidateWorkflowsRequest(BaseModel):
    nodes: list[WorkflowNodeWire] = Field(default_factory=list)
    edges: list[WorkflowEdgeWire] = Field(default_factory=list)

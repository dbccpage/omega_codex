from __future__ import annotations

from dataclasses import asdict
from typing import Annotated, Literal
from pydantic import Field, model_validator
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.entities.typed_workflow import (
    TypedWorkflowV1,
    WorkflowBindingV1,
    WorkflowInputV1,
    WorkflowNodeV1,
)
from .typed_capabilities_v1 import Identifier, StrictWire, canonical_bytes
from .typed_workflow_v1_support import Digest, Slot, canonical_workflow_bytes, parse_typed_workflow
from .workflow_binding_wire_v1 import WorkflowBindingWireV1
from .workflow_input_wire_v1 import WorkflowInputWireV1
from .workflow_node_wire_v1 import WorkflowNodeWireV1


class TypedWorkflowWireV1(StrictWire):
    schema_version: Literal["oewas.typed-workflow.v1"]
    canonicalization_profile: Literal["oewas.sorted-ascii-json.v1"]
    authority_effect: Literal["None"]
    workflow_id: Identifier
    root_node_id: Identifier
    nodes: Annotated[tuple[WorkflowNodeWireV1, ...], Field(min_length=1, max_length=128)]
    bindings: Annotated[tuple[WorkflowBindingWireV1, ...], Field(max_length=127)]
    inputs: Annotated[tuple[WorkflowInputWireV1, ...], Field(max_length=1024)]

    def to_domain(self) -> TypedWorkflowV1:
        return TypedWorkflowV1(
            self.workflow_id,
            self.root_node_id,
            tuple((node.to_domain() for node in self.nodes)),
            tuple((binding.to_domain() for binding in self.bindings)),
            tuple((port.to_domain() for port in self.inputs)),
        )

    @classmethod
    def from_domain(cls, workflow: TypedWorkflowV1) -> TypedWorkflowWireV1:
        if type(workflow) is not TypedWorkflowV1:
            raise ValueError("expected exact TypedWorkflowV1")
        data = {
            "schema_version": "oewas.typed-workflow.v1",
            "canonicalization_profile": "oewas.sorted-ascii-json.v1",
            "authority_effect": "None",
            **asdict(workflow),
        }
        return cls.model_validate_json(canonical_bytes(data))

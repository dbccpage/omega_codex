from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field
from .typed_capabilities_v1 import Colour, StrictWire, canonical_bytes
from .typed_workflow_v1 import Digest
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.entities.operation_v3 import PortSpecV3
from ..domain.value_objects.content_digest import ContentDigest
from ..domain.value_objects.identifier import ColourId, SchemaRef
from ..domain.value_objects.planning import PlanSearchRequestV1
from .workflow_planning_v1_support import parse_planning_request
from .planning_port_v1 import PlanningPortV1


class WorkflowPlanningRequestV1(StrictWire):
    schema_version: Literal["oeop.workflow-planning-request.v1"]
    inputs: Annotated[tuple[PlanningPortV1, ...], Field(max_length=128)]
    output: PlanningPortV1
    allowed_operation_ids: Annotated[frozenset[str], Field(max_length=64)]
    allowed_effects: frozenset[str] = frozenset()
    allowed_tool_refs: frozenset[str] = frozenset()
    max_nodes: Annotated[int, Field(ge=1, le=128)] = 32
    max_depth: Annotated[int, Field(ge=1, le=16)] = 8
    max_expanded_states: Annotated[int, Field(ge=1, le=100000)] = 10000
    max_candidates: Annotated[int, Field(ge=1, le=10)] = 3

    def to_domain(self):
        return PlanSearchRequestV1(
            tuple((p.to_domain() for p in self.inputs)),
            self.output.to_domain(),
            self.allowed_operation_ids,
            self.allowed_effects,
            self.allowed_tool_refs,
            self.max_nodes,
            self.max_depth,
            self.max_expanded_states,
            self.max_candidates,
        )

from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .workflow_comparison_v1 import HygieneFixtureV1, WorkflowComparisonRequestV1


class WorkflowComparisonRequestV2(WorkflowComparisonRequestV1):
    schema_version: Literal["oeop.workflow-comparison-request.v2"] = (
        "oeop.workflow-comparison-request.v2"
    )
    max_cases: Annotated[int, Field(ge=1, le=50)] = 50
    max_calls: Annotated[int, Field(ge=1, le=120)] = 120
    max_cost_microusd: Annotated[int, Field(ge=1, le=25000000)] = 25000000
    max_output_tokens: Annotated[int, Field(ge=1, le=100000)] = 100000
    batch_size: Literal[2] = 2

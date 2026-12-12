"""Explicit Anthropic continuation with custody of the prior refused run."""
from typing import Annotated, Literal
from pydantic import Field
from .workflow_comparison_v2 import WorkflowComparisonRequestV2


class WorkflowComparisonRequestV3(WorkflowComparisonRequestV2):
    schema_version: Literal["oeop.workflow-comparison-request.v3"] = "oeop.workflow-comparison-request.v3"
    profile: Literal["live"] = "live"
    provider: Literal["anthropic"] = "anthropic"
    model: Literal["claude-haiku-4-5-20251001"] = "claude-haiku-4-5-20251001"
    max_calls: Annotated[int, Field(ge=1, le=119)] = 119
    max_cost_microusd: Annotated[int, Field(ge=1, le=24839232)] = 24839232
    prior_report: Annotated[str, Field(min_length=1, max_length=512)]
    prior_receipt_digest: Annotated[str, Field(pattern=r"^sha256:[0-9a-f]{64}$")]

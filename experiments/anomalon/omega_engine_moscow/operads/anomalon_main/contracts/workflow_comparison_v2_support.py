from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .workflow_comparison_v1 import HygieneFixtureV1, WorkflowComparisonRequestV1

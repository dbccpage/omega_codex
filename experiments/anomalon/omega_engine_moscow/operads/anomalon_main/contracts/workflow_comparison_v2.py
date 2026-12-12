from __future__ import annotations

"""Batched pilot limits; historical v1 contracts remain unchanged."""
from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .workflow_comparison_v1 import HygieneFixtureV1, WorkflowComparisonRequestV1
from .hygiene_fixture_bank_v2 import HygieneFixtureBankV2
from .workflow_comparison_request_v2 import WorkflowComparisonRequestV2

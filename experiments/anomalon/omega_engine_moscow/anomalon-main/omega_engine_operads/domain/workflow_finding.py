from __future__ import annotations
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Mapping
from .planar_substitution import OperadOperation, SubstitutionError
from .planar_substitution import substitute as _substitute
from .workflow_graph_support import (
    REQUIRED_WORKFLOW_KEYS,
    _pipeline_step,
    _require_keys,
    unknown_operations,
    validate_workflow,
)


@dataclass(frozen=True, slots=True)
class WorkflowFinding:
    """One defect, bound to the workflow and step that produced it."""

    workflow_id: str
    code: str
    detail: str
    step_index: int | None = None
    operation: object | None = None

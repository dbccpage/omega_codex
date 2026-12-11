from __future__ import annotations

import hashlib
import json
from pathlib import PurePosixPath
from typing import Literal
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .ddc_code_repair_v1_support import (
    EXECUTOR_METHODS,
    STAGES,
    assess,
    canonical,
    relative_file,
    sha256,
)
from ._wire import _Wire


class RepairOperationWireV1(_Wire):
    schema_version: Literal["oeop.ddc-code-repair-operation.v1"]
    operation_id: str
    stage: Literal["C", "R", "E", "I", "M", "T"]
    input: Literal["request", "state"]
    output: Literal["state", "terminal"]
    effects: tuple[Literal["read_source", "write_workspace", "run_check", "emit_evidence"], ...]
    instruction: str = Field(min_length=1, max_length=2048)

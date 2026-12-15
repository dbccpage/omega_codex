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


class LocalCheckV1(_Wire):
    check_id: str = Field(pattern="^[a-z][a-z0-9_-]{0,63}$")
    argv: tuple[str, ...] = Field(min_length=1, max_length=32)
    timeout_seconds: int = Field(default=20, ge=1, le=60)

    @model_validator(mode="after")
    def literal_arguments(self):
        if any((not arg or "\x00" in arg for arg in self.argv)):
            raise ValueError("CHECK_ARGUMENT_REFUSED")
        return self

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
from .local_check_v1 import LocalCheckV1
from ._wire import _Wire


class CodeRepairRequestV1(_Wire):
    schema_version: Literal["oeop.ddc-code-repair-request.v1"] = "oeop.ddc-code-repair-request.v1"
    run_key: str = Field(pattern="^[a-zA-Z0-9][a-zA-Z0-9_-]{0,79}$")
    objective: str = Field(min_length=1, max_length=2048)
    sources: dict[str, str] = Field(min_length=1, max_length=64)
    write_paths: tuple[str, ...] = Field(min_length=1, max_length=32)
    checks: tuple[LocalCheckV1, ...] = Field(min_length=1, max_length=16)
    candidate_patch: str = Field(min_length=1, max_length=65536)

    @model_validator(mode="after")
    def fixed_scope(self):
        for name, digest in self.sources.items():
            relative_file(name)
            if len(digest) != 64 or any((c not in "0123456789abcdef" for c in digest)):
                raise ValueError("SOURCE_DIGEST_REFUSED")
        if (
            len({name.casefold() for name in self.sources}) != len(self.sources)
            or len(set(self.write_paths)) != len(self.write_paths)
            or (not set(self.write_paths) <= set(self.sources))
            or (len({check.check_id for check in self.checks}) != len(self.checks))
        ):
            raise ValueError("REPAIR_SCOPE_REFUSED")
        return self

    @property
    def candidate_id(self) -> str:
        return sha256(self.candidate_patch.encode("utf-8"))

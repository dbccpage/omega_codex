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
from .check_observation_v1 import CheckObservationV1
from .repair_refusal_v1 import RepairRefusalV1
from ._wire import _Wire


class RepairStateV1(_Wire):
    run_key: str
    candidate_id: str
    request_digest: str
    source_root: str
    phase: Literal["captured", "observed", "evaluated", "incorporated", "disposed"]
    source_manifest: dict[str, str] = Field(default_factory=dict)
    changed_paths: tuple[str, ...] = ()
    baseline: tuple[CheckObservationV1, ...] = ()
    after: tuple[CheckObservationV1, ...] = ()
    refusal: RepairRefusalV1 | None = None
    immune_observation: dict = Field(default_factory=dict)
    lineage_id: str | None = None
    integration_residuals: tuple[str, ...] = ()
    outcome: str | None = None

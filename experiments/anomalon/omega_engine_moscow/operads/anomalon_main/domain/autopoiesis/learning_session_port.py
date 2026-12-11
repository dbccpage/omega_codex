from __future__ import annotations

import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .autopoiesis_error import AutopoiesisError
from .ports import ArtifactLocation, HarvestVaultPort
from .learning_support import (
    KINDS,
    LEARNER_VERSION,
    OUTCOMES,
    artifact_text_digest,
    canonical,
    digest,
)


class LearningSessionPort(Protocol):
    """Learning bookkeeping in the current atomic store transaction."""

    def lookup_lesson(self, lesson_id: str) -> Result[ReviewedLesson | None, AutopoiesisError]: ...

    def record_lesson(
        self, lesson_id: str, candidate_id: str, outcome: str, url: str | None = None
    ) -> Result[None, AutopoiesisError]: ...

    def finish(self, job_id: str, receipt: dict) -> Result[dict, AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .reviewed_lesson import ReviewedLesson

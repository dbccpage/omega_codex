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


class PublisherPort(Protocol):
    def publish(
        self, workspace: str, candidate: LearningCandidate, validation: dict
    ) -> Result[str, AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .learning_candidate import LearningCandidate

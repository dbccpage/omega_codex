from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from .artifact_verification_status import ArtifactVerificationStatus


@dataclass(frozen=True)
class ArtifactVerificationResult:
    """Explicit result of artifact custody verification."""

    status: ArtifactVerificationStatus
    path: str
    expected_sha256: str
    actual_sha256: Optional[str] = None
    message: str = ""

    @property
    def is_verified(self) -> bool:
        return self.status == ArtifactVerificationStatus.VERIFIED

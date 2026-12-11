from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path
from typing import Protocol
from .models import AgentDefV1, EstateCatalogSnapshotV1, SkillDefV1, WorkflowDefV1


class EstateCatalogRepositoryProtocol(Protocol):
    """Protocol for accessing immutable catalog snapshots."""

    def get_snapshot(self) -> EstateCatalogSnapshotV1:
        """Get the current loaded estate catalog snapshot."""
        ...

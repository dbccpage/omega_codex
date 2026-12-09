"""Lean mechanization use cases.

Target resolution parses lakefile models and returns reports.
Filesystem access stays behind LeanWorkspacePort.
"""

from anomalon.omega_engine.research_papers.use_cases.mechanization.target_resolution import (
    BaselineManager,
    LakefileParser,
    LeanTargetResolutionGate,
    TargetResolver,
)

__all__ = [
    "BaselineManager",
    "LakefileParser",
    "LeanTargetResolutionGate",
    "TargetResolver",
]

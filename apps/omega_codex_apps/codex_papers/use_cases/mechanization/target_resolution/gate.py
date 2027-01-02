"""Use case orchestrator for the Lean target resolution gate."""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop import Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_papers.domain.mechanization.target_resolution_models import (
    BaselineComparison,
    LeanWorkspacePort,
)
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.baseline import (
    BaselineManager,
)
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.parser import (
    LakefileParser,
)
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.resolver import (
    TargetResolver,
)


class LeanTargetResolutionGate:
    """Orchestrates lake target parsing, measurement, and ratchet validation."""

    def __init__(
        self,
        source: LeanWorkspacePort,
        parser: LakefileParser | None = None,
        resolver: TargetResolver | None = None,
        baseline_mgr: BaselineManager | None = None,
    ) -> None:
        self.parser = parser if parser is not None else LakefileParser(source)
        self.resolver = resolver if resolver is not None else TargetResolver(source, parser=self.parser)
        self.baseline_mgr = baseline_mgr if baseline_mgr is not None else BaselineManager(source)

    def run_check(
        self, root_dir: Path, baseline_path: Path
    ) -> Result[
        tuple[Mapping[str, int], Mapping[str, tuple[str, ...]], BaselineComparison],
        Refusal,
    ]:
        """Check the tree against the baseline and return current counts, collisions, and delta."""
        current = self.resolver.measure(root_dir)
        if current.is_err:
            return current
        collisions = self.resolver.collisions(root_dir)
        if collisions.is_err:
            return collisions
        loaded = self.baseline_mgr.load_baseline(baseline_path)
        if loaded.is_err:
            return loaded
        base_targets, base_collisions = loaded.unwrap()
        comparison = self.baseline_mgr.evaluate_delta(
            current_targets=current.unwrap(),
            baseline_targets=base_targets,
            current_collisions=collisions.unwrap(),
            baseline_collisions=base_collisions,
        )
        return Ok((current.unwrap(), collisions.unwrap(), comparison))

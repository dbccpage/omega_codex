"""Lean target resolution adapter for receipt-truth checks.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/infrastructure/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:infrastructure:cicd:lean_target_measurement:v1
Scope fence: Cross-package Lean target measurement adapter; creates no execution authority.
"""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path

from anomalon.omega_engine.operations.domain.rop import Err, Ok, Refusal, Result
from anomalon.omega_engine.operations.infrastructure.cicd.codex_research_root import (
    CODEX_RESEARCH_PACKAGE_ABSENT,
    install_research_package,
)


class LeanTargetMeasurementAdapter:
    """Delegate target measurement to the Omega Codex research package."""

    def measure(self, repo_root: Path) -> Result[Mapping[str, int], Refusal]:
        if not install_research_package():
            return Err(
                Refusal(
                    code="LEAN_TARGET_MEASUREMENT_UNAVAILABLE",
                    message=CODEX_RESEARCH_PACKAGE_ABSENT,
                    locus=str(repo_root),
                )
            )
        try:
            from anomalon.omega_engine.research_papers.infrastructure.mechanization.filesystem_source import (
                FilesystemMechanizationSource,
            )
            from anomalon.omega_engine.research_papers.use_cases.mechanization.target_resolution import (
                LakefileParser,
                TargetResolver,
            )

            source = FilesystemMechanizationSource()
            resolver = TargetResolver(source, parser=LakefileParser(source))
            measured = resolver.measure(repo_root)
            if measured.is_err:
                return Err(measured.unwrap_err())
            return Ok(measured.unwrap())
        except (ImportError, OSError, RuntimeError, SystemExit, ValueError) as exc:
            return Err(
                Refusal(
                    code="LEAN_TARGET_MEASUREMENT_UNAVAILABLE",
                    message=str(exc) or type(exc).__name__,
                    locus=str(repo_root),
                )
            )


__all__ = ["LeanTargetMeasurementAdapter"]

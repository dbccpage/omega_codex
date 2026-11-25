"""Checkout-root adapter for the research workbench.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result


def locate_repository_root(start: Path | None = None) -> Result[Path, Refusal]:
    """Locate the checkout that contains this application and the atlas sources."""

    origin = start if start is not None else Path(__file__)
    if not isinstance(origin, Path):
        return Err(
            Refusal(
                code="REPOSITORY_ROOT_NOT_FOUND",
                message="Repository root lookup requires a pathlib.Path start",
                locus="repository_root",
            )
        )
    this_file = origin.resolve()
    for candidate in this_file.parents:
        if (
            (candidate / "omega_engine_atlas").is_dir()
            or (candidate / "research" / "coda_all_universe" / "coda_atlas").is_dir()
            or (
                candidate
                / "apps"
                / "codex_papers"
                / "infrastructure"
                / "workbench"
                / "reference_sources"
            ).is_dir()
        ):
            return Ok(candidate)
    return Err(
        Refusal(
            code="REPOSITORY_ROOT_NOT_FOUND",
            message="Could not locate the repository root from the application path",
            locus=str(this_file),
        )
    )


__all__ = ["locate_repository_root"]

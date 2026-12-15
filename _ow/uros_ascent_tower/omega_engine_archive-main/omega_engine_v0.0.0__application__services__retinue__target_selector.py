"""
--- yaml
title: retinue_target_selector
file_name: target_selector.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

TARGET SELECTOR: FILE SELECTION FOR ADVERSARIAL AUDIT
======================================================

Three selection modes:
- from_paths: user-specified file paths
- from_goo: hardcoded GOO_INVENTORY
- from_glob: glob pattern matching
"""

from __future__ import annotations

import glob as glob_mod
from pathlib import Path

from .types import AuditTarget
from anomalon_kernel.domain.primitives.result import Err, Ok, Result
from anomalon_kernel.frontend.ui.dialogue_generator import GOO_INVENTORY


def _read_file(path: str, reason: str) -> Result[AuditTarget, str]:
    """Read a single file into an AuditTarget."""
    p = Path(path)
    if not p.exists():
        return Err(f"File not found: {path}")
    if not p.is_file():
        return Err(f"Not a file: {path}")
    try:
        content = p.read_text(encoding="utf-8")
    except Exception as e:
        return Err(f"Failed to read {path}: {e}")
    return Ok(
        AuditTarget(
            file_path=str(p),
            content=content,
            selection_reason=reason,
        )
    )


def from_paths(paths: list[str]) -> Result[list[AuditTarget], str]:
    """Load AuditTargets from user-specified file paths.

    Returns Ok with all successfully loaded targets, or Err if none could be loaded.
    """
    targets: list[AuditTarget] = []
    errors: list[str] = []
    for path in paths:
        result = _read_file(path, "user_specified")
        if isinstance(result, Ok):
            targets.append(result.value)
        else:
            errors.append(result.error)
    if not targets:
        return Err(f"No files loaded: {'; '.join(errors)}")
    return Ok(targets)


def from_goo() -> Result[list[AuditTarget], str]:
    """Load AuditTargets from the hardcoded GOO_INVENTORY."""
    paths = list(GOO_INVENTORY)
    targets: list[AuditTarget] = []
    for path in paths:
        result = _read_file(path, "goo_inventory")
        if isinstance(result, Ok):
            targets.append(result.value)
    if not targets:
        return Err("No GOO_INVENTORY files could be loaded")
    return Ok(targets)


def from_glob(pattern: str, *, max_files: int = 5) -> Result[list[AuditTarget], str]:
    """Load AuditTargets matching a glob pattern.

    Parameters
    ----------
    pattern:
        Glob pattern (e.g. 'anomalon_kernel/**/*.py').
    max_files:
        Maximum number of files to load.
    """
    matched = sorted(glob_mod.glob(pattern, recursive=True))
    if not matched:
        return Err(f"No files matched pattern: {pattern}")
    targets: list[AuditTarget] = []
    for path in matched[:max_files]:
        result = _read_file(path, f"glob:{pattern}")
        if isinstance(result, Ok):
            targets.append(result.value)
    if not targets:
        return Err(f"No files could be read from pattern: {pattern}")
    return Ok(targets)


__all__ = [
    "from_glob",
    "from_goo",
    "from_paths",
]

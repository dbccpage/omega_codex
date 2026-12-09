#!/usr/bin/env python3
"""Compatibility entrypoint forwarding to anomalon.omega_engine.operations.use_cases.cicd.impacted_crates."""

from __future__ import annotations

import sys
from pathlib import Path

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from anomalon.omega_engine.operations.use_cases.cicd.impacted_crates import (
    GLOBAL_INVALIDATORS,
    REPO_ROOT,
    WORKSPACE_MANIFEST,
    WORKSPACE_PREFIX,
    changed_paths_from_git,
    load_workspace,
    main,
    normalize,
    owning_package,
    reverse_closure,
    select,
    self_test,
)

__all__ = [
    "GLOBAL_INVALIDATORS",
    "REPO_ROOT",
    "WORKSPACE_MANIFEST",
    "WORKSPACE_PREFIX",
    "changed_paths_from_git",
    "load_workspace",
    "main",
    "normalize",
    "owning_package",
    "reverse_closure",
    "select",
    "self_test",
]

if __name__ == "__main__":
    sys.exit(main())

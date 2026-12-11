"""Sanitized subprocess environments for review adapters."""

from __future__ import annotations

import os
from collections.abc import Mapping

from .review_contracts import (
    _PYTHON_INJECTION_ENV_EXACT,
    LOCAL_CI_AUDIT_ENV_FORCE,
    LOCAL_CI_BYPASS_ENV_EXACT,
    LOCAL_CI_BYPASS_ENV_PREFIXES,
)


def sanitize_local_ci_env(
    base_env: Mapping[str, str] | None = None,
) -> dict[str, str]:
    """Remove bypass/Python injection while preserving Git attacks for refusal."""
    environment = dict(base_env if base_env is not None else os.environ)
    for key in tuple(environment):
        upper = key.upper()
        if (
            any(upper.startswith(prefix) for prefix in LOCAL_CI_BYPASS_ENV_PREFIXES)
            or upper in LOCAL_CI_BYPASS_ENV_EXACT
            or upper in _PYTHON_INJECTION_ENV_EXACT
            or upper in LOCAL_CI_AUDIT_ENV_FORCE
        ):
            del environment[key]
    environment.update(LOCAL_CI_AUDIT_ENV_FORCE)
    return environment


def github_environment(
    base_env: Mapping[str, str] | None = None,
) -> dict[str, str]:
    """Pin GitHub CLI routing without discarding the caller's credential."""
    environment = dict(base_env if base_env is not None else os.environ)
    for key in tuple(environment):
        if key.upper() in {"GH_CONFIG_DIR", "GH_HOST", "GH_REPO"}:
            del environment[key]
    environment["GH_HOST"] = "github.com"
    environment["GH_PROMPT_DISABLED"] = "1"
    return environment

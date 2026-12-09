"""Reader and pinning validator for estate train versions.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from collections.abc import Mapping
from pathlib import Path

import tomllib

from anomalon.omega_engine.operations.domain.release.errors import VersionPinError

REPO_ROOT = Path(__file__).resolve().parents[3]
HOST_DIRS = (".agents", ".claude", ".codex")


def get_train_version(text: str | None) -> str:
    """Parse the declared release train version from already-read VERSION text."""
    if text is None:
        raise FileNotFoundError("Missing .agents/VERSION")
    return text.strip()


def get_cargo_workspace_version(text: str) -> str:
    """Parse workspace package version from already-read Cargo.toml text."""
    data = tomllib.loads(text)
    return str(data["workspace"]["package"]["version"]).strip()


def get_pyproject_version(text: str) -> str:
    """Parse project version from already-read pyproject.toml text."""
    data = tomllib.loads(text)
    return str(data["project"]["version"]).strip()


def semver_to_pep440(semver_str: str) -> str:
    """Map SemVer pre-release notation to canonical PEP 440 notation.

    E.g. '1.0.0-rc.1' -> '1.0.0rc1', '0.0.0-a00' -> '0.0.0a0'
    """
    # 1.0.0-rc.1 -> 1.0.0rc1
    m = re.match(r"^(\d+\.\d+\.\d+)-rc\.(\d+)$", semver_str)
    if m:
        return f"{m.group(1)}rc{m.group(2)}"
    # 0.0.0-a00 -> 0.0.0a0
    m = re.match(r"^(\d+\.\d+\.\d+)-a00$", semver_str)
    if m:
        return f"{m.group(1)}a0"
    return semver_str


def pep440_to_semver(pep440_str: str) -> str:
    """Map PEP 440 notation to SemVer notation.

    E.g. '1.0.0rc1' -> '1.0.0-rc.1'
    """
    m = re.match(r"^(\d+\.\d+\.\d+)rc(\d+)$", pep440_str)
    if m:
        return f"{m.group(1)}-rc.{m.group(2)}"
    m = re.match(r"^(\d+\.\d+\.\d+)a0$", pep440_str)
    if m:
        return f"{m.group(1)}-a00"
    return pep440_str


def assert_version_pinning(
    train_text: str | None,
    host_texts: Mapping[str, str | None],
    cargo_text: str,
    pyproject_text: str,
) -> None:
    """Verify that all active host VERSION texts agree with the package manifest texts."""
    train_version = get_train_version(train_text)

    for host in HOST_DIRS:
        raw = host_texts.get(host)
        if raw is None:
            raise VersionPinError(f"Missing {host}/VERSION")
        host_content = raw.strip()
        if host_content != train_version:
            raise VersionPinError(
                f"Host {host}/VERSION ({host_content}) diverged from train version ({train_version})"
            )

    cargo_version = get_cargo_workspace_version(cargo_text)
    pyproject_version = get_pyproject_version(pyproject_text)
    if cargo_version != train_version:
        raise VersionPinError(
            f"Cargo workspace version ({cargo_version}) != train version ({train_version})"
        )

    expected_pep440 = semver_to_pep440(train_version)
    if pyproject_version != expected_pep440:
        raise VersionPinError(
            f"pyproject.toml version ({pyproject_version}) != expected PEP 440 ({expected_pep440})"
        )

"""Domain protocols (ports) for CICD domain.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:ports:v1
Scope fence: Pure domain port interfaces and process-local port bindings; creates no execution authority.
"""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path
from typing import Any, Protocol, Union, runtime_checkable

from anomalon.omega_engine.operations.domain.rop import Refusal, Result


@runtime_checkable
class WorkflowLoaderProtocol(Protocol):
    """Domain protocol for loading and validating workflow graphs."""

    def validate_all(self, directory: Any) -> list[Any]: ...

    def unknown_operations(self, reports: list[Any]) -> list[str]: ...


class NullWorkflowLoader:
    """Null Object fallback implementation for test isolation."""

    def validate_all(self, directory: Any) -> list[Any]:
        return []

    def unknown_operations(self, reports: list[Any]) -> list[str]:
        return []


@runtime_checkable
class GitBlobReaderPort(Protocol):
    """Domain protocol for reading Git repository blobs and diffs."""

    def read_blob(self, spec: str, repo_root: Path) -> bytes: ...

    def read_diff(self, base_rev: str, target_rev: str, repo_root: Path) -> str: ...


@runtime_checkable
class GitStagedPathsPort(Protocol):
    """Domain protocol for reading staged paths and repository root."""

    def read_staged_paths(self, repo_root: Path) -> list[str]: ...

    def show_toplevel(self) -> str: ...


@runtime_checkable
class LeanTargetMeasurementPort(Protocol):
    """Measure declared Lean targets whose roots cannot resolve."""

    def measure(self, repo_root: Path) -> Result[Mapping[str, int], Refusal]: ...


@runtime_checkable
class TautologyAllowlistStorePort(Protocol):
    """Domain protocol for reading and writing the tautology scan allowlist."""

    def read_allowlist(self, path: Union[str, Path]) -> dict: ...

    def write_allowlist(self, path: Union[str, Path], allowlist_data: dict) -> None: ...


_GIT_BLOB_READER: GitBlobReaderPort | None = None
_GIT_STAGED_PATHS_PORT: GitStagedPathsPort | None = None
_TAUTOLOGY_ALLOWLIST_STORE: TautologyAllowlistStorePort | None = None


def register_git_blob_reader_port(reader: GitBlobReaderPort | None) -> None:
    global _GIT_BLOB_READER
    _GIT_BLOB_READER = reader


def get_git_blob_reader_port() -> GitBlobReaderPort:
    """Return the registered reader. The domain does not construct a git process."""
    if _GIT_BLOB_READER is None:
        raise RuntimeError(
            "GIT_BLOB_READER_UNBOUND: register an infrastructure reader; "
            "the domain does not invoke git."
        )
    return _GIT_BLOB_READER


def register_git_staged_paths_port(port: GitStagedPathsPort | None) -> None:
    global _GIT_STAGED_PATHS_PORT
    _GIT_STAGED_PATHS_PORT = port


def get_git_staged_paths_port() -> GitStagedPathsPort:
    """Return the registered staged-path port. Unbound is an error, not a git shell."""
    if _GIT_STAGED_PATHS_PORT is None:
        raise RuntimeError(
            "GIT_STAGED_PATHS_UNBOUND: register an infrastructure reader; "
            "the domain does not invoke git."
        )
    return _GIT_STAGED_PATHS_PORT


def register_tautology_allowlist_store(
    store: TautologyAllowlistStorePort | None,
) -> None:
    global _TAUTOLOGY_ALLOWLIST_STORE
    _TAUTOLOGY_ALLOWLIST_STORE = store


def get_tautology_allowlist_store() -> TautologyAllowlistStorePort:
    """Return the registered store. The domain does not open the allowlist file."""
    if _TAUTOLOGY_ALLOWLIST_STORE is None:
        raise RuntimeError(
            "TAUTOLOGY_ALLOWLIST_STORE_UNBOUND: register an infrastructure store; "
            "the domain does not open the allowlist file."
        )
    return _TAUTOLOGY_ALLOWLIST_STORE


__all__ = [
    "GitBlobReaderPort",
    "GitStagedPathsPort",
    "LeanTargetMeasurementPort",
    "NullWorkflowLoader",
    "TautologyAllowlistStorePort",
    "WorkflowLoaderProtocol",
    "get_git_blob_reader_port",
    "get_git_staged_paths_port",
    "get_tautology_allowlist_store",
    "register_git_blob_reader_port",
    "register_git_staged_paths_port",
    "register_tautology_allowlist_store",
]

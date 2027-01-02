"""Narrow dynamic loader for locally checked-out paper implementations.

The loader is intentionally explicit: it loads only a source descriptor named
by the application, never scans for arbitrary modules, and returns errors as
data for a demo receipt. Loading a source file is not a validation of its
claims or an assertion that its optional dependencies are installed.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import importlib.util
import sys
from pathlib import Path
from types import ModuleType

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.boundary import SourceLoad
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import SourceDescriptor
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.workbench.repository_root import (
    locate_repository_root,
)


def _module_name(descriptor: SourceDescriptor, path: Path) -> str:
    digest = hashlib.sha256(str(path).encode("utf-8")).hexdigest()[:16]
    safe_identifier = "".join(
        character if character.isalnum() else "_" for character in descriptor.identifier
    )
    return "_coda_omega_dda_{0}_{1}".format(safe_identifier, digest)


def load_source(descriptor: SourceDescriptor, repository_root: Path | None = None) -> SourceLoad:
    """Load a known source implementation from its fixed local path.

    Failures stay in the result so the workbench can record a bounded fallback.
    """

    if type(descriptor) is not SourceDescriptor:
        raise TypeError("load_source requires a SourceDescriptor")
    root = repository_root
    if root is None:
        located = locate_repository_root()
        if located.is_err:
            return SourceLoad(
                descriptor=descriptor,
                available=False,
                module=None,
                error=located.unwrap_err().message,
            )
        root = located.unwrap()
    if not isinstance(root, Path):
        return SourceLoad(
            descriptor=descriptor,
            available=False,
            module=None,
            error="repository root must be a pathlib.Path",
        )
    return _load_at(descriptor, descriptor.path(root))


def _load_at(descriptor: SourceDescriptor, path: Path) -> SourceLoad:
    if not path.is_file():
        return SourceLoad(
            descriptor=descriptor,
            available=False,
            module=None,
            error="source file is not present: {0}".format(path),
        )

    module_name = _module_name(descriptor, path)
    existing = sys.modules.get(module_name)
    if isinstance(existing, ModuleType):
        return SourceLoad(descriptor=descriptor, available=True, module=existing)

    specification = importlib.util.spec_from_file_location(module_name, str(path))
    if specification is None or specification.loader is None:
        return SourceLoad(
            descriptor=descriptor,
            available=False,
            module=None,
            error="could not construct an import specification",
        )

    module = importlib.util.module_from_spec(specification)
    sys.modules[module_name] = module
    try:
        specification.loader.exec_module(module)
    except Exception as exc:
        sys.modules.pop(module_name, None)
        dependency_hint = ""
        if descriptor.optional_dependency:
            dependency_hint = " (optional dependency: {0})".format(descriptor.optional_dependency)
        return SourceLoad(
            descriptor=descriptor,
            available=False,
            module=None,
            error="{0}: {1}{2}".format(type(exc).__name__, str(exc), dependency_hint),
        )
    if not isinstance(module, ModuleType):
        sys.modules.pop(module_name, None)
        return SourceLoad(
            descriptor=descriptor,
            available=False,
            module=None,
            error="import did not produce a module",
        )
    return SourceLoad(descriptor=descriptor, available=True, module=module)


def require_source(
    descriptor: SourceDescriptor,
    repository_root: Path | None = None,
) -> Result[ModuleType, Refusal]:
    """Return a source module or a refusal when the adapter cannot be loaded."""

    loaded = load_source(descriptor, repository_root)
    if not loaded.available or loaded.module is None:
        return Err(
            Refusal(
                code="SOURCE_ADAPTER_UNAVAILABLE",
                message="Source adapter {0} is unavailable: {1}".format(
                    descriptor.identifier,
                    loaded.error or "unknown loading error",
                ),
                locus=descriptor.identifier,
            )
        )
    return Ok(loaded.module)


__all__ = ["load_source", "require_source"]

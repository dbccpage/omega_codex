"""Clean Architecture and DDD Fitness Function Tests for Swarm Control Context."""

from __future__ import annotations

import ast
import importlib
import importlib.util
import inspect
import sys
from dataclasses import is_dataclass
from pathlib import Path

CONTEXT_ROOT = Path(__file__).resolve().parents[3] / "contexts" / "swarm_control"
CONTEXT_PACKAGE = "omega_engine_governance.domain.swarm_control"


def _python_files(layer: str) -> tuple[Path, ...]:
    return tuple(sorted((CONTEXT_ROOT / layer).rglob("*.py")))


def _module_name(path: Path) -> str:
    relative = path.relative_to(CONTEXT_ROOT).with_suffix("")
    parts = relative.parts[:-1] if relative.name == "__init__" else relative.parts
    return ".".join((CONTEXT_PACKAGE, *parts))


def _package_name(path: Path) -> str:
    module = _module_name(path)
    return module if path.name == "__init__.py" else module.rsplit(".", 1)[0]


def _resolved_imports(path: Path) -> tuple[str, ...]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    imports: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0:
                if node.module:
                    imports.append(node.module)
                continue
            resolved = importlib.util.resolve_name(
                "." * node.level + (node.module or ""), _package_name(path)
            )
            if node.module:
                imports.append(resolved)
            else:
                imports.extend(
                    f"{resolved}.{alias.name}"
                    for alias in node.names
                    if alias.name != "*"
                )
    return tuple(imports)


def _is_allowed(module: str, prefixes: tuple[str, ...]) -> bool:
    if module.split(".", 1)[0] in sys.stdlib_module_names:
        return True
    return any(
        module == prefix or module.startswith(prefix + ".") for prefix in prefixes
    )


def test_domain_never_imports_application_or_infrastructure() -> None:
    """Domain layer must only import Python standard library, shared kernel, and intra-domain modules."""
    allowed = (
        f"{CONTEXT_PACKAGE}.domain",
        "omega_engine_governance.domain.shared_kernel",
    )
    violations = {
        path.relative_to(CONTEXT_ROOT).as_posix(): module
        for path in _python_files("domain")
        for module in _resolved_imports(path)
        if not _is_allowed(module, allowed)
    }
    assert violations == {}


def test_application_never_imports_infrastructure() -> None:
    """Application layer must only import domain, application ports, shared kernel, and standard library."""
    allowed = (
        f"{CONTEXT_PACKAGE}.application",
        f"{CONTEXT_PACKAGE}.domain",
        "omega_engine_governance.domain.shared_kernel",
    )
    violations = {
        path.relative_to(CONTEXT_ROOT).as_posix(): module
        for path in _python_files("application")
        for module in _resolved_imports(path)
        if not _is_allowed(module, allowed)
    }
    assert violations == {}


def test_domain_dataclasses_are_frozen_value_objects() -> None:
    """Every dataclass in domain must be frozen to preserve value immutability."""
    unfrozen: list[str] = []
    for path in _python_files("domain"):
        module_name = _module_name(path)
        module = importlib.import_module(module_name)
        for name, value in inspect.getmembers(module, inspect.isclass):
            if is_dataclass(value) and value.__module__ == module_name:
                params = getattr(value, "__dataclass_params__", None)
                if params is not None and not params.frozen:
                    unfrozen.append(f"{module_name}.{name}")
    assert unfrozen == []

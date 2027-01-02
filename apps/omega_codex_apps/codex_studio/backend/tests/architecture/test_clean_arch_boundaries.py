"""AST inward-dependency Clean Architecture boundary tests for Codex Studio."""

from __future__ import annotations

import ast
from pathlib import Path

BACKEND_ROOT = Path(__file__).resolve().parents[2]
DOMAIN_DIR = BACKEND_ROOT / "domain"
APPLICATION_DIR = BACKEND_ROOT / "application"

FORBIDDEN_DOMAIN_ROOTS = frozenset(
    {
        "alembic",
        "fastapi",
        "os",
        "pathlib",
        "psycopg",
        "psycopg2",
        "pydantic",
        "pytest",
        "sqlalchemy",
        "subprocess",
    }
)
FORBIDDEN_DOMAIN_INTERNAL = (
    "omega_engine_applications.omega_codex_apps.codex_studio.backend.application",
    "omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure",
)
FORBIDDEN_APP_ROOTS = frozenset({"alembic", "fastapi", "psycopg", "psycopg2", "sqlalchemy"})
FORBIDDEN_APP_INTERNAL = ("omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure",)


def _collect_imports(source: str) -> list[str]:
    tree = ast.parse(source)
    imports: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module is not None:
            imports.append(node.module)
    return imports


def _find_violations(
    source: str,
    forbidden_roots: frozenset[str],
    forbidden_prefixes: tuple[str, ...],
) -> list[str]:
    found: list[str] = []
    for mod in _collect_imports(source):
        root = mod.split(".", 1)[0]
        if root in forbidden_roots or mod.startswith(forbidden_prefixes):
            found.append(mod)
    return found


def test_ast_checker_catches_synthetic_boundary_violation() -> None:
    """Negative self-test ensuring AST boundary detector fails when a leak exists."""
    leaky_source = "import sqlalchemy\nfrom omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence import config\n"
    violations = _find_violations(leaky_source, FORBIDDEN_DOMAIN_ROOTS, FORBIDDEN_DOMAIN_INTERNAL)
    assert "sqlalchemy" in violations
    assert "omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence" in violations


def test_domain_layer_is_a_pure_inward_sink() -> None:
    """Domain modules must not depend on OS/IO, ORM, web frameworks, or outer layers."""
    py_files = sorted(DOMAIN_DIR.rglob("*.py"))
    assert len(py_files) >= 8
    all_violations: dict[str, list[str]] = {}
    for file_path in py_files:
        violations = _find_violations(
            file_path.read_text(encoding="utf-8"),
            FORBIDDEN_DOMAIN_ROOTS,
            FORBIDDEN_DOMAIN_INTERNAL,
        )
        if violations:
            all_violations[str(file_path.relative_to(BACKEND_ROOT))] = violations
    assert all_violations == {}


def test_application_layer_does_not_import_infrastructure() -> None:
    """Application layer may depend on domain ports only, never concrete persistence."""
    py_files = sorted(APPLICATION_DIR.rglob("*.py"))
    assert len(py_files) >= 2
    all_violations: dict[str, list[str]] = {}
    for file_path in py_files:
        violations = _find_violations(
            file_path.read_text(encoding="utf-8"),
            FORBIDDEN_APP_ROOTS,
            FORBIDDEN_APP_INTERNAL,
        )
        if violations:
            all_violations[str(file_path.relative_to(BACKEND_ROOT))] = violations
    assert all_violations == {}

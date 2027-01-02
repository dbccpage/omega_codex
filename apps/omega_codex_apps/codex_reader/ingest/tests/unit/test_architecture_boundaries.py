"""Executable Clean Architecture fitness gate for omega_engine_applications/omega_codex_apps/codex_reader/{ingest,chat_api}."""

from __future__ import annotations

import ast
from pathlib import Path

APP_ROOT = Path(__file__).resolve().parents[3]
FORBIDDEN_DOMAIN_EXTERNALS = {
    "psycopg",
    "psycopg2",
    "yaml",
    "subprocess",
    "urllib",
    "http",
    "requests",
    "httpx",
    "fastapi",
    "supabase",
}


def _imported_modules(path: Path) -> set[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    found: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                found.add(alias.name)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            found.add(mod)
    return found


def test_ingest_domain_has_zero_outward_or_io_imports() -> None:
    domain_dir = APP_ROOT / "ingest" / "domain"
    for py_file in sorted(domain_dir.rglob("*.py")):
        imports = _imported_modules(py_file)
        for imp in imports:
            top = imp.split(".")[0]
            assert top not in FORBIDDEN_DOMAIN_EXTERNALS, f"{py_file} imports forbidden external {imp!r}"
            assert "infrastructure" not in imp, f"{py_file} imports infrastructure: {imp!r}"
            assert "entrypoints" not in imp, f"{py_file} imports entrypoints: {imp!r}"
            assert "use_cases" not in imp, f"{py_file} imports use_cases: {imp!r}"


def test_ingest_use_cases_never_import_infrastructure_or_entrypoints() -> None:
    uc_dir = APP_ROOT / "ingest" / "use_cases"
    for py_file in sorted(uc_dir.rglob("*.py")):
        imports = _imported_modules(py_file)
        for imp in imports:
            assert "infrastructure" not in imp, f"{py_file} imports infrastructure: {imp!r}"
            assert "entrypoints" not in imp, f"{py_file} imports entrypoints: {imp!r}"


def test_chat_api_domain_and_use_cases_obey_inward_dependency_rule() -> None:
    domain_dir = APP_ROOT / "chat_api" / "domain"
    for py_file in sorted(domain_dir.rglob("*.py")):
        imports = _imported_modules(py_file)
        for imp in imports:
            top = imp.split(".")[0]
            assert top not in FORBIDDEN_DOMAIN_EXTERNALS, f"{py_file} imports forbidden external {imp!r}"
            assert "infrastructure" not in imp, f"{py_file} imports infrastructure: {imp!r}"
            assert "entrypoints" not in imp, f"{py_file} imports entrypoints: {imp!r}"
            assert "use_cases" not in imp, f"{py_file} imports use_cases: {imp!r}"

    uc_dir = APP_ROOT / "chat_api" / "use_cases"
    for py_file in sorted(uc_dir.rglob("*.py")):
        imports = _imported_modules(py_file)
        for imp in imports:
            assert "infrastructure" not in imp, f"{py_file} imports infrastructure: {imp!r}"
            assert "entrypoints" not in imp, f"{py_file} imports entrypoints: {imp!r}"

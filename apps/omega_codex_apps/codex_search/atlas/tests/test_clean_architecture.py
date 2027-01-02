"""AST Clean Architecture inward-dependency and layer-purity tests for omega_engine_applications/omega_codex_apps/codex_search/atlas."""

from __future__ import annotations

import ast
import importlib.util
from pathlib import Path
import unittest

ATLAS_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ATLAS_ROOT.parents[2]

DOMAIN_FORBIDDEN_STDLIB = frozenset(
    {"sqlite3", "subprocess", "urllib", "argparse", "playwright", "yaml", "zipfile", "tempfile", "shutil", "os"}
)
DOMAIN_ALLOWED_STDLIB = frozenset(
    {
        "__future__",
        "base64",
        "collections",
        "contextlib",
        "csv",
        "dataclasses",
        "enum",
        "functools",
        "gzip",
        "hashlib",
        "io",
        "json",
        "math",
        "pathlib",
        "re",
        "typing",
        "unicodedata",
        "xml",
        "zlib",
    }
)
USE_CASE_FORBIDDEN = frozenset(
    {"infrastructure", "controllers", "frontend", "sqlite3", "subprocess", "urllib", "argparse", "playwright", "yaml"}
)


def _iter_py_files(subdir: str) -> list[Path]:
    return sorted((ATLAS_ROOT / subdir).rglob("*.py"))


def _resolve_import_segments(file_path: Path, node: ast.AST) -> list[tuple[str, ...]]:
    rel_parts = file_path.relative_to(REPO_ROOT).parent.parts
    if isinstance(node, ast.Import):
        return [tuple(alias.name.split(".")) for alias in node.names]
    if isinstance(node, ast.ImportFrom):
        if node.level:
            drop = node.level - 1
            if drop > len(rel_parts):
                return [()]
            base = rel_parts[: len(rel_parts) - drop]
            if node.module:
                return [tuple(base) + tuple(node.module.split("."))]
            return [tuple(base) + (alias.name,) for alias in node.names]
        if node.module:
            return [tuple(node.module.split("."))]
    return []


class CleanArchitectureTests(unittest.TestCase):
    def test_no_nested_applications_layer_root(self) -> None:
        nested = [p for p in ATLAS_ROOT.rglob("applications") if p.is_dir()]
        self.assertEqual(nested, [], f"Forbidden nested 'applications' directory found: {nested}")

    def test_domain_is_pure_sink_with_no_outer_or_io_imports(self) -> None:
        for py_file in _iter_py_files("domain"):
            tree = ast.parse(py_file.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if not isinstance(node, (ast.Import, ast.ImportFrom)):
                    continue
                if isinstance(node, ast.ImportFrom) and node.module == "pathlib":
                    imported_names = {a.name for a in node.names}
                    self.assertTrue(
                        imported_names <= {"PurePosixPath"},
                        f"{py_file.relative_to(REPO_ROOT)}:{node.lineno} imports forbidden pathlib symbols: {imported_names}",
                    )
                for segments in _resolve_import_segments(py_file, node):
                    self.assertTrue(segments, f"Escaping relative import in {py_file}")
                    top = segments[0]
                    self.assertNotIn(
                        top,
                        DOMAIN_FORBIDDEN_STDLIB,
                        f"{py_file.relative_to(REPO_ROOT)}:{node.lineno} imports forbidden I/O module {top!r}",
                    )
                    self.assertTrue(
                        set(segments).isdisjoint({"use_cases", "infrastructure", "controllers", "frontend"}),
                        f"{py_file.relative_to(REPO_ROOT)}:{node.lineno} imports outer layer: {'.'.join(segments)}",
                    )
                    if not (len(segments) >= 4 and segments[:4] == ("apps", "codex_search", "atlas", "domain")):
                        self.assertIn(
                            top,
                            DOMAIN_ALLOWED_STDLIB,
                            f"{py_file.relative_to(REPO_ROOT)}:{node.lineno} imports non-allowlisted module {top!r}",
                        )

    def test_use_cases_depend_only_on_domain_and_pure_stdlib(self) -> None:
        for py_file in _iter_py_files("use_cases"):
            tree = ast.parse(py_file.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if not isinstance(node, (ast.Import, ast.ImportFrom)):
                    continue
                for segments in _resolve_import_segments(py_file, node):
                    self.assertTrue(segments)
                    self.assertTrue(
                        set(segments).isdisjoint(USE_CASE_FORBIDDEN),
                        f"{py_file.relative_to(REPO_ROOT)}:{node.lineno} imports forbidden outer/driver module: {'.'.join(segments)}",
                    )

    def test_infrastructure_never_imports_controllers(self) -> None:
        for py_file in _iter_py_files("infrastructure"):
            tree = ast.parse(py_file.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if not isinstance(node, (ast.Import, ast.ImportFrom)):
                    continue
                for segments in _resolve_import_segments(py_file, node):
                    self.assertNotIn(
                        "controllers",
                        segments,
                        f"{py_file.relative_to(REPO_ROOT)}:{node.lineno} imports controllers: {'.'.join(segments)}",
                    )

    def test_governance_check_inward_dependencies_passes(self) -> None:
        script = REPO_ROOT / ".agents/skills/governance-clean-arch/scripts/check_inward_dependencies.py"
        spec = importlib.util.spec_from_file_location("check_inward_dependencies", script)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        manifest = mod.load_manifest(mod.MANIFEST)
        violations = mod.check_pure_domain_sink(REPO_ROOT, frozenset(manifest["outer_layers"]))
        self.assertEqual(violations, [])


if __name__ == "__main__":
    unittest.main()

"""Executable Clean Architecture dependency rules for the swarm context."""

from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

CONTEXT_ROOT = Path(__file__).resolve().parents[3] / "contexts" / "swarm_control"


def _imports(path: Path) -> list[tuple[int, str, int]]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    imports: list[tuple[int, str, int]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports.extend((0, alias.name, node.lineno) for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            imports.append((node.level, node.module or "", node.lineno))
    return imports


class ArchitectureTests(unittest.TestCase):
    def test_domain_imports_only_domain_and_standard_library(self) -> None:
        violations: list[str] = []
        for path in (CONTEXT_ROOT / "domain").glob("*.py"):
            for level, module, line in _imports(path):
                if level > 0:
                    continue
                root = module.split(".", 1)[0]
                if root not in sys.stdlib_module_names:
                    violations.append(f"{path.name}:{line}:{module}")
        self.assertEqual(violations, [])

    def test_application_does_not_import_adapters(self) -> None:
        violations: list[str] = []
        for path in (CONTEXT_ROOT / "application").glob("*.py"):
            for _, module, line in _imports(path):
                if "adapters" in module.split("."):
                    violations.append(f"{path.name}:{line}:{module}")
        self.assertEqual(violations, [])


if __name__ == "__main__":
    unittest.main()

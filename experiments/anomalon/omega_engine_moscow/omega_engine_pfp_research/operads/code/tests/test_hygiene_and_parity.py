"""Zero-float AST hygiene gate and cross-language parity vector verification."""

from __future__ import annotations

import ast
import json
import pathlib
import sys
import unittest

_CODE_ROOT = pathlib.Path(__file__).resolve().parents[1]
_PKG_DIR = _CODE_ROOT / "pfp_operads"
_VECTORS_PATH = pathlib.Path(__file__).resolve().parent / "parity_vectors.json"

if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

from pfp_operads import CANONICAL_COLOURS, Colour
from pfp_operads.cli import generate_parity_vectors

_FORBIDDEN_IMPORTS = frozenset(
    {
        "anomalon",
        "cmath",
        "decimal",
        "math",
        "numpy",
        "omega_engine_operads",
        "omega_engine_operations",
        "operads",
        "scipy",
    }
)


class TestHygieneAndParity(unittest.TestCase):
    def test_zero_float_and_no_legacy_imports_or_asserts_ast(self) -> None:
        py_files = sorted(_PKG_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 10)

        for py_file in py_files:
            source = py_file.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"Float literal {node.value!r} forbidden in {py_file}:{node.lineno}")
                if isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name) and node.func.id == "float":
                        self.fail(f"float() call forbidden in {py_file}:{node.lineno}")
                if isinstance(node, ast.Name) and node.id == "float":
                    self.fail(f"float identifier forbidden in {py_file}:{node.lineno}")
                if isinstance(node, ast.Assert):
                    self.fail(f"Production assert forbidden in {py_file}:{node.lineno}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        if top in _FORBIDDEN_IMPORTS or top.startswith("omega_engine_"):
                            self.fail(f"Forbidden import {alias.name!r} in {py_file}:{node.lineno}")
                if isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    if top in _FORBIDDEN_IMPORTS or top.startswith("omega_engine_"):
                        self.fail(f"Forbidden import {node.module!r} in {py_file}:{node.lineno}")

    def test_closed_c10_colour_set_exact(self) -> None:
        expected = (
            "Audit",
            "Code",
            "Contract",
            "Diagram",
            "Ledger",
            "Paper",
            "Post",
            "Proof",
            "Receipt",
            "State",
        )
        self.assertEqual(CANONICAL_COLOURS, expected)
        self.assertEqual(tuple(c.value for c in Colour), expected)

    def test_parity_vectors_file_matches_generator_exactly(self) -> None:
        self.assertTrue(_VECTORS_PATH.is_file(), msg=f"Missing {_VECTORS_PATH}")
        on_disk = json.loads(_VECTORS_PATH.read_text(encoding="utf-8"))
        generated = generate_parity_vectors()
        self.assertEqual(on_disk, generated)


if __name__ == "__main__":
    unittest.main()

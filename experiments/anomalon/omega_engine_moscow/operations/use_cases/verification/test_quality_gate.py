"""Mechanical AST-based Test Quality & Silent Skip Detector Gate.

AuthorityEffect: None.
Scans Python test files to detect:
1. Bare return statements inside test functions (silent bypass).
2. Sole existence assertions without behavioral verification (tautological existence).
3. pytest.skip without declared authorization.
4. Missing assertions in test_* functions.
"""

from __future__ import annotations

import argparse
import ast
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Sequence


@dataclass(frozen=True)
class QualityFinding:
    severity: str
    file_path: str
    line_number: int
    test_name: str
    check_code: str
    message: str

    def render(self) -> str:
        return (
            f"[{self.severity}] {self.file_path}:{self.line_number} "
            f"({self.test_name}) - {self.check_code}: {self.message}"
        )


class TestQualityInspector(ast.NodeVisitor):
    __test__ = False

    def __init__(self, file_path: str):
        super().__init__()
        self.file_path = file_path
        self.findings: list[QualityFinding] = []
        self.current_function: str | None = None

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        if node.name.startswith("test_"):
            prev_func = self.current_function
            self.current_function = node.name
            self._inspect_test_body(node)
            self.generic_visit(node)
            self.current_function = prev_func
        else:
            self.generic_visit(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        if node.name.startswith("test_"):
            prev_func = self.current_function
            self.current_function = node.name
            self._inspect_test_body(node)
            self.generic_visit(node)
            self.current_function = prev_func
        else:
            self.generic_visit(node)

    def _inspect_test_body(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef
    ) -> None:
        has_assert = False
        statements = node.body

        # Check all nodes recursively within the test function using Python 3.10+ structural pattern matching
        for subnode in ast.walk(node):
            match subnode:
                # 1. Detect bare return (silent skip / bypass)
                case ast.Return(value=None):
                    self.findings.append(
                        QualityFinding(
                            severity="ERROR",
                            file_path=self.file_path,
                            line_number=subnode.lineno,
                            test_name=node.name,
                            check_code="BARE_RETURN_SILENT_SKIP",
                            message=(
                                "Test contains bare 'return' statement allowing"
                                " silent bypass."
                            ),
                        )
                    )

                # 2. Tautological existence assertions (e.g. `assert path.exists()`)
                case ast.Assert(test=ast.Call(func=ast.Attribute(attr="exists"))) if len(statements) == 1:
                    has_assert = True
                    self.findings.append(
                        QualityFinding(
                            severity="WARN",
                            file_path=self.file_path,
                            line_number=subnode.lineno,
                            test_name=node.name,
                            check_code="TAUTOLOGICAL_EXISTENCE_ONLY",
                            message=(
                                "Test sole assertion is .exists()"
                                " without validating schema or"
                                " contents."
                            ),
                        )
                    )

                # 3. Standard assertion tracking
                case ast.Assert():
                    has_assert = True

                # 4. Explicit pytest.skip directive
                case ast.Expr(value=ast.Call(func=ast.Attribute(attr="skip"))):
                    self.findings.append(
                        QualityFinding(
                            severity="WARN",
                            file_path=self.file_path,
                            line_number=subnode.lineno,
                            test_name=node.name,
                            check_code="PYTEST_SKIP_DETECTED",
                            message=(
                                "Test contains explicit pytest.skip directive."
                            ),
                        )
                    )

        if not has_assert:
            # Look for unittest self.assert* calls or pytest.raises
            unittest_asserts = [
                n
                for n in ast.walk(node)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Attribute)
                and n.func.attr.startswith("assert")
            ]
            pytest_raises = [
                n
                for n in ast.walk(node)
                if isinstance(n, ast.With)
                and any(
                    isinstance(item.context_expr, ast.Call)
                    and isinstance(item.context_expr.func, ast.Attribute)
                    and item.context_expr.func.attr == "raises"
                    for item in n.items
                )
            ]
            if not unittest_asserts and not pytest_raises:
                self.findings.append(
                    QualityFinding(
                        severity="ERROR",
                        file_path=self.file_path,
                        line_number=node.lineno,
                        test_name=node.name,
                        check_code="MISSING_ASSERTION",
                        message="Test function contains zero assert statements.",
                    )
                )


def audit_test_file(file_path: Path) -> list[QualityFinding]:
    try:
        source = file_path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(file_path))
    except (SyntaxError, UnicodeDecodeError, OSError) as err:
        return [
            QualityFinding(
                severity="ERROR",
                file_path=str(file_path),
                line_number=1,
                test_name="<file>",
                check_code="PARSE_ERROR",
                message=str(err),
            )
        ]

    inspector = TestQualityInspector(str(file_path))
    inspector.visit(tree)
    return inspector.findings


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="AST Test Quality Gate & Silent Skip Inspector"
    )
    parser.add_argument(
        "paths", nargs="+", help="Paths to test files or directories"
    )
    args = parser.parse_args(argv)

    total_findings: list[QualityFinding] = []
    for raw_path in args.paths:
        p = Path(raw_path)
        if p.is_file() and p.suffix == ".py":
            total_findings.extend(audit_test_file(p))
        elif p.is_dir():
            for py_file in p.glob("**/test_*.py"):
                total_findings.extend(audit_test_file(py_file))

    print(f"=== Test Quality Gate Audit ({len(total_findings)} findings) ===")
    errors = 0
    for f in total_findings:
        print(" ", f.render())
        if f.severity == "ERROR":
            errors += 1

    return 1 if errors > 0 else 0


if __name__ == "__main__":
    sys.exit(main())

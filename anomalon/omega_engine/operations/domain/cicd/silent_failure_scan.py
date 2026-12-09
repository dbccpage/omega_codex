"""Find silent failures, swallowed exceptions, and unhandled error fall-throughs.

Adapts ECC's silent-failure-hunter pattern to verify Railway-Oriented Programming (ROP)
and Result[T, Refusal] monad purity across Python and Rust codebases.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:silent_failure_scan:v1
Scope fence: Pure AST/source scanner detecting swallowed exceptions and bare unwraps; creates no execution authority.
"""

from __future__ import annotations

import ast
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Sequence

from anomalon.omega_engine.operations.domain.cicd.disk_binding import require_text_reader


def _is_pass_or_ellipsis(body: list[ast.stmt]) -> bool:
    if len(body) != 1:
        return False
    stmt = body[0]
    if isinstance(stmt, ast.Pass):
        return True
    return (
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Constant)
        and stmt.value.value is ...
    )


@dataclass(frozen=True)
class SilentFailureFinding:
    path: str
    line: int
    kind: str
    code: str
    message: str


class PythonFailureVisitor(ast.NodeVisitor):
    def __init__(self, filename: str) -> None:
        super().__init__()
        self.filename = filename
        self.findings: list[SilentFailureFinding] = []

    def visit_ExceptHandler(self, node: ast.ExceptHandler) -> None:
        if node.type is None:
            self.findings.append(
                SilentFailureFinding(
                    path=self.filename,
                    line=node.lineno,
                    kind="BARE_EXCEPT",
                    code="ROP_SWALLOWED_EXCEPTION",
                    message="Bare 'except:' handler catches BaseException and swallows control flow.",
                )
            )
        if _is_pass_or_ellipsis(node.body):
            exc_name = ast.unparse(node.type) if node.type else "bare"
            self.findings.append(
                SilentFailureFinding(
                    path=self.filename,
                    line=node.lineno,
                    kind="SWALLOWED_EXCEPTION",
                    code="ROP_SILENT_DROP",
                    message=f"Exception handler for '{exc_name}' contains only pass/... without logging, re-raising, or returning typed Refusal.",
                )
            )
        self.generic_visit(node)


def scan_python_source(code: str, filename: str) -> list[SilentFailureFinding]:
    try:
        tree = ast.parse(code, filename=filename)
    except SyntaxError as exc:
        return [
            SilentFailureFinding(
                path=filename,
                line=exc.lineno or 1,
                kind="UNPARSEABLE_SOURCE",
                code="ROP_PARSE_FAILURE",
                message=(
                    "Refusing to treat unparseable Python as clean: "
                    f"{exc.msg}"
                ),
            )
        ]
    visitor = PythonFailureVisitor(filename)
    visitor.visit(tree)
    return visitor.findings


RUST_UNWRAP_PATTERN = re.compile(r"\.(unwrap|expect)\s*\(")


def _is_bare_rust_unwrap(line: str, prev_line: str) -> bool:
    if not RUST_UNWRAP_PATTERN.search(line) or line.strip().startswith("//"):
        return False
    lower_line = line.lower()
    lower_prev = prev_line.lower()
    return not any(
        marker in lower_line or marker in lower_prev
        for marker in ("safety:", "invariant:")
    )


def scan_rust_source(code: str, filename: str) -> list[SilentFailureFinding]:
    if "/tests/" in filename.replace("\\", "/") or filename.endswith("tests.rs"):
        return []
    findings: list[SilentFailureFinding] = []
    in_test_cfg = False
    prev_line = ""
    for idx, line in enumerate(code.splitlines(), start=1):
        if "#[cfg(test)]" in line or "mod tests {" in line:
            in_test_cfg = True
        if not in_test_cfg and _is_bare_rust_unwrap(line, prev_line):
            findings.append(
                SilentFailureFinding(
                    path=filename,
                    line=idx,
                    kind="RUST_BARE_UNWRAP",
                    code="ROP_RUST_PANIC_RISK",
                    message="Bare unwrap/expect in production crate without an explicit Safety/Invariant doc comment.",
                )
            )
        prev_line = line
    return findings


def scan_file(path: Path) -> list[SilentFailureFinding]:
    if not path.is_file():
        return []
    try:
        content = require_text_reader().read_text(str(path))
    except (OSError, UnicodeError) as exc:
        return [
            SilentFailureFinding(
                path=str(path),
                line=1,
                kind="UNREADABLE_SOURCE",
                code="ROP_READ_FAILURE",
                message=(
                    "Refusing to treat unreadable source as clean: "
                    f"{type(exc).__name__}: {exc}"
                ),
            )
        ]

    if path.suffix == ".py":
        return scan_python_source(content, str(path))
    elif path.suffix == ".rs":
        return scan_rust_source(content, str(path))
    return []


_SKIP_PARTS = (".git", "target", "node_modules", "__pycache__")


def _is_scanned_source(path: Path) -> bool:
    if path.suffix not in (".py", ".rs"):
        return False
    return not any(skip in path.parts for skip in _SKIP_PARTS)


def _scan_tree(root_path: Path) -> list[SilentFailureFinding]:
    findings: list[SilentFailureFinding] = []
    for path in root_path.rglob("*"):
        if _is_scanned_source(path):
            findings.extend(scan_file(path))
    return findings


def _scan_root(root_path: Path) -> list[SilentFailureFinding]:
    if root_path.is_file():
        return scan_file(root_path)
    if root_path.is_dir():
        return _scan_tree(root_path)
    return []


def _report_findings(findings: list[SilentFailureFinding]) -> int:
    if not findings:
        print("Silent Failure Hunter: 0 silent failure sites detected across target files.")
        return 0
    print(f"Silent Failure Hunter: found {len(findings)} suspect sites:")
    for finding in findings:
        print(f"  {finding.path}:{finding.line} [{finding.kind}] {finding.message}")
    return 1


def main(argv: Sequence[str] | None = None) -> int:
    args = list(argv or sys.argv[1:])
    paths = [Path(p) for p in args] if args else [Path(".")]
    findings: list[SilentFailureFinding] = []
    for root_path in paths:
        findings.extend(_scan_root(root_path))
    return _report_findings(findings)


if __name__ == "__main__":
    sys.exit(main())

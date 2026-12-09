"""Find modules whose only importer is the test that proves they work.

Sprints 035, 036 and 037 each opened by finding correct, well-tested code that
nothing called: a Lossless Roundtrip Law with no caller outside its own module,
an associativity evaluator that a declaration never consulted, a workflow
validator imported by nothing. Sprint 037 stated the diagnosis and the remedy in
one line -- *"before accepting that a stated law is enforced, grep for who calls
the thing that enforces it"* -- and no sprint built the grep.

This is that grep, with a denominator.

**Why a diff cannot catch this.** A review sees the function and its test, both
correct, both well written. What it cannot see is the absence of an importer:
nothing in a diff shows you a call that was never added. The defect is in the
shape of the whole tree, which is exactly what a tool is for and a reader is not.

**The distinction that decides a finding.** A module is *wired* if some file
imports it that is not its own test. A module imported only by
`test_<name>.py` is enforcing its invariants over an empty production surface --
the invariant holds, and holds of nothing. That is not the same as dead code: the
module may be correct, valuable, and waiting for a caller that is genuinely
scheduled. So this reports, and does not delete.

An entrypoint is not a finding. A module with a `main()` and a
`__main__` guard is called by a person or a gate rather than by an import, and
flagging it would train the reader to ignore the report -- which is how a
detector stops being read.

AuthorityEffect: None. Reports; promotes nothing, deletes nothing.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:uncalled_module_audit:v1
Scope fence: Pure import-graph wiring scanner over injected text ports; creates no execution authority.
"""

from __future__ import annotations

import argparse
import ast
import sys
from dataclasses import dataclass
from pathlib import Path

from anomalon.omega_engine.operations.domain.cicd.disk_binding import require_text_reader

#: Directory names whose contents are tests rather than callers.
TEST_MARKERS: frozenset[str] = frozenset(
    {"tests", "test", "_tests_unit", "_tests_integration", "_tests_e2e"}
)

SKIP_DIRS: frozenset[str] = frozenset(
    {"__pycache__", ".git", ".venv", "node_modules", "target", ".scratch"}
)


class UncalledModuleError(RuntimeError):
    """Raised when the scan cannot run, rather than reporting an empty tree clean."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code


@dataclass(frozen=True, slots=True)
class ModuleFinding:
    """A module whose only importers are tests."""

    path: str
    stem: str
    test_importers: tuple[str, ...]

    def render(self) -> str:
        tests = ", ".join(self.test_importers) or "<none>"
        return f"{self.path}  imported only by: {tests}"


@dataclass(frozen=True, slots=True)
class WiringReport:
    findings: tuple[ModuleFinding, ...]
    modules_scanned: int
    files_read: int

    @property
    def is_clean(self) -> bool:
        return not self.findings

    def coverage(self) -> tuple[int, int]:
        """Unwired against scanned, as a pair. Never a percentage."""
        return len(self.findings), self.modules_scanned


def _is_test_path(path: Path) -> bool:
    if path.name.startswith("test_") or path.name.endswith("_test.py"):
        return True
    return any(part in TEST_MARKERS for part in path.parts)


def _extract_import_node_names(node: ast.AST) -> set[str]:
    if isinstance(node, ast.Import):
        return {part for alias in node.names for part in alias.name.split(".")}
    if isinstance(node, ast.ImportFrom):
        parts = set(node.module.split(".")) if node.module else set()
        parts.update(alias.name for alias in node.names)
        return parts
    return set()


def _imported_names(path: Path) -> set[str]:
    """Every module stem this file imports, however it spells the import."""
    try:
        tree = ast.parse(require_text_reader().read_text(str(path)))
    except (SyntaxError, UnicodeDecodeError):
        return set()
    names: set[str] = set()
    for node in ast.walk(tree):
        names.update(_extract_import_node_names(node))
    return names


def _has_entrypoint(path: Path) -> bool:
    """A module run as a command is called, just not by an import."""
    try:
        text = require_text_reader().read_text(str(path))
    except (OSError, UnicodeDecodeError):
        return False
    return '__name__ == "__main__"' in text or "__name__ == '__main__'" in text


def _python_files(root: Path) -> list[Path]:
    return [
        path
        for path in sorted(root.rglob("*.py"))
        if not any(part in SKIP_DIRS for part in path.parts)
    ]


def _collect_python_files(roots: list[Path]) -> list[Path]:
    files: list[Path] = []
    for root in roots:
        if root.exists():
            files.extend(_python_files(root))
    if not files:
        raise UncalledModuleError(
            "NO_MODULES_FOUND",
            f"no python under {[r.as_posix() for r in roots]}; "
            "an empty scan reports every law enforced and proves nothing",
        )
    return files


def _module_finding_if_test_only(
    module: Path, imports_by_file: dict[Path, set[str]]
) -> ModuleFinding | None:
    stem = module.stem
    non_test: list[Path] = []
    tests: list[Path] = []
    for path, names in imports_by_file.items():
        if path != module and stem in names:
            (tests if _is_test_path(path) else non_test).append(path)
    if tests and not non_test:
        return ModuleFinding(
            path=module.as_posix(),
            stem=stem,
            test_importers=tuple(p.name for p in sorted(tests)),
        )
    return None


def audit(roots: list[Path]) -> WiringReport:
    """Report modules under `roots` whose only importers are tests."""
    files = _collect_python_files(roots)
    imports_by_file = {path: _imported_names(path) for path in files}
    candidates = [
        path
        for path in files
        if not _is_test_path(path)
        and path.name != "__init__.py"
        and not _has_entrypoint(path)
    ]
    findings = [
        finding
        for module in candidates
        if (finding := _module_finding_if_test_only(module, imports_by_file))
        is not None
    ]
    return WiringReport(tuple(findings), len(candidates), len(files))


def format_report(report: WiringReport) -> str:
    unwired, scanned = report.coverage()
    lines = ["=== UNCALLED MODULE AUDIT ==="]
    for finding in report.findings:
        lines.append("  " + finding.render())
    lines.append("")
    lines.append(
        f"{unwired} of {scanned} importable modules are imported only by their "
        f"own tests ({report.files_read} files read)."
    )
    if report.is_clean:
        lines.append("PASS: every scanned module has a caller outside its tests.")
    else:
        lines.append(
            "Each enforces its invariants over an empty production surface. "
            "That is a scheduling question, not a defect -- report, do not delete."
        )
    lines.append("AuthorityEffect: None")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """Exit 0 when every module has a caller, 1 when any does not, 2 on refusal."""
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(description="Find modules with no caller.")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument("--path", action="append", default=None)
    args = parser.parse_args(argv)
    repo_root = Path(args.repo_root).resolve()

    if args.path:
        roots = [Path(p) if Path(p).is_absolute() else repo_root / p for p in args.path]
    else:
        roots = [
            repo_root / "anomalon/omega_engine/operations",
            repo_root / "anomalon/omega_engine/operads",
            repo_root / "anomalon/omega_engine/pfp",
        ]

    try:
        report = audit(roots)
    except UncalledModuleError as error:
        print(f"REFUSED [{error.code}] {error}")
        return 2
    print(format_report(report))
    return 1 if not report.is_clean else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

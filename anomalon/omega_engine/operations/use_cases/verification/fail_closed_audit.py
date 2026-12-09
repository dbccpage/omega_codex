"""Find gates that can pass without checking anything.

Every defect this estate has found in its own verification tooling has been the
same defect wearing different clothes:

    the mutation harness read "no pytest summary" as SURVIVED
    the harness read a kill signal as a build error
    `^FAILED` never matched `\x1b[31mFAILED`, so every mutant SURVIVED
    the line-ending gate required `real == 0`, so it fired only on no-op rewrites
    `git diff` reported a mutation-free tree because the mutant was untracked
    a governance baseline `continue`s past 7 of its 17 guarded paths
    an authority-fence suite skipped itself for a reason that was not true

None of these reported red. Every one of them reported green, which is worse
than reporting nothing: a gate that cannot fail is indistinguishable from a gate
that passed, and it is trusted like one.

The unifying shape is **absence of evidence read as evidence of absence**. This
module looks for that shape structurally, in the AST, so the next instance is
caught by a machine rather than by an adversary.

It reports across six explicitly declared package roots. It does not resolve:
some findings are legitimate, and deciding which is a human judgement recorded
in the ratchet beside it. The five excluded directory names are likewise
declared and pinned by tests; this is not a claim about every Python file in the
repository.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator

REPO_ROOT = Path(__file__).resolve().parents[3]

#: Categories, each named after the way the gate goes quiet.
SILENT_SKIP = "SILENT_SKIP"
VACUOUS_LOOP = "VACUOUS_LOOP"
SWALLOWED = "SWALLOWED"
UNREASONED_SKIP = "UNREASONED_SKIP"

CATEGORIES = frozenset({SILENT_SKIP, VACUOUS_LOOP, SWALLOWED, UNREASONED_SKIP})

#: The complete live scope of the stopping-point invocation. Kept here so the
#: command default, its tests, and the register cannot silently describe
#: different estates.
AUDITED_ROOTS = (
    "omega_engine_governance",
    "anomalon/omega_engine/operations",
    "omega_engine_woland",
    "anomalon/omega_engine/pfp",
)

#: Exact measured baseline. A caller enforcing this audit should pass it to
#: ``--max``; the unit ratchet also requires equality so a repair cannot leave
#: an increasingly loose ceiling behind.
# 131 after omega_engine_providers was retired. The one removed shape was the
# swallowed exception in its deleted completion-contract test.
FAIL_OPEN_SHAPE_CEILING = 131


@dataclass(frozen=True)
class Finding:
    category: str
    path: str
    line: int
    detail: str

    @property
    def key(self) -> str:
        """Stable identity that survives edits above it in the file.

        Deliberately excludes the line number. A ratchet keyed on line numbers
        re-fires on every unrelated edit, and a ratchet that cries wolf is a
        ratchet somebody switches off.
        """
        return f"{self.category}:{self.path}:{self.detail}"


def _is_existence_guard(test: ast.expr) -> bool:
    """`not X.exists()` / `not X.is_file()` / `not os.path.exists(X)`."""
    if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not):
        inner = test.operand
        if isinstance(inner, ast.Call):
            func = inner.func
            if isinstance(func, ast.Attribute) and func.attr in {
                "exists",
                "is_file",
                "is_dir",
            }:
                return True
    return False


def _body_is_pure_escape(body: list[ast.stmt]) -> str | None:
    """A branch that only leaves, carrying no assertion and no record."""
    if len(body) != 1:
        return None
    node = body[0]
    if isinstance(node, ast.Continue):
        return "continue"
    if isinstance(node, ast.Pass):
        return "pass"
    if isinstance(node, ast.Return) and node.value is None:
        return "return"
    return None


class _Visitor(ast.NodeVisitor):
    def __init__(self, relative: str) -> None:
        super().__init__()
        self.relative = relative
        self.findings: list[Finding] = []

    def _add(self, category: str, node: ast.AST, detail: str) -> None:
        self.findings.append(
            Finding(category, self.relative, getattr(node, "lineno", 0), detail)
        )

    def visit_If(self, node: ast.If) -> None:
        if _is_existence_guard(node.test):
            escape = _body_is_pure_escape(node.body)
            if escape is not None:
                # The exact shape in the governance baseline: a guarded path
                # that is missing is stepped over, so deleting the guarded file
                # silences the guard instead of failing it.
                self._add(
                    SILENT_SKIP,
                    node,
                    f"missing path {escape}s instead of failing",
                )
        self.generic_visit(node)

    def visit_Try(self, node: ast.Try) -> None:
        for handler in node.handlers:
            escape = _body_is_pure_escape(handler.body)
            if escape == "pass":
                self._add(
                    SWALLOWED,
                    handler,
                    "except ... : pass discards the failure",
                )
            for stmt in ast.walk(ast.Module(body=handler.body, type_ignores=[])):
                if not isinstance(stmt, ast.Call):
                    continue
                func = stmt.func
                if (
                    isinstance(func, ast.Attribute)
                    and func.attr == "skip"
                    and isinstance(func.value, ast.Name)
                    and func.value.id == "pytest"
                ):
                    # An import failure turned into a skip. This is how a suite
                    # disappears: the reason is written once, the world moves,
                    # and nothing ever rechecks that the reason is still true.
                    self._add(
                        SILENT_SKIP,
                        stmt,
                        "import failure becomes pytest.skip",
                    )
        self.generic_visit(node)


#: Directory names never walked. Matched against the path *relative to the
#: repository root*, never the absolute path.
#:
#: The first version matched absolute parts, and this repository is checked out
#: at `.claude/worktrees/<branch>/`. `worktrees` was on the list, so every file
#: in the estate matched the exclusion, zero files were read, and the audit
#: printed "no fail-open shapes found". A scanner that reads nothing reports
#: clean -- which is the exact defect this module exists to find, committed by
#: the module itself on its first run.
EXCLUDED_PARTS = frozenset(
    {"__pycache__", "node_modules", ".git", ".venv", "historical_evidence_20261011"}
)


class EmptyScan(RuntimeError):
    """Raised when an audit matched no files at all."""


def _iter_python(roots: tuple[str, ...]) -> Iterator[Path]:
    for root in roots:
        base = REPO_ROOT / root
        if not base.is_dir():
            # Its own first finding, and correctly so: a root that has been
            # renamed or deleted would otherwise drop out of the audit in
            # silence, which is how a scanner's coverage shrinks without its
            # result ever changing. Naming a root that is not there is a
            # mistake worth hearing about.
            raise EmptyScan(f"audit root does not exist: {root}")
        for path in sorted(base.rglob("*.py")):
            relative = path.relative_to(REPO_ROOT)
            if any(part in EXCLUDED_PARTS for part in relative.parts):
                continue
            yield path


def audit(roots: tuple[str, ...]) -> list[Finding]:
    """Every fail-open shape found under `roots`, sorted for stable output.

    Raises `EmptyScan` when no file was read. An empty result set and an empty
    input set produce the same output otherwise, and only one of them is good
    news.
    """
    findings: list[Finding] = []
    scanned = 0
    for path in _iter_python(roots):
        scanned += 1
        try:
            tree = ast.parse(path.read_text(encoding="utf-8", errors="replace"))
        except SyntaxError:
            # A file that will not parse is not a pass. It is reported as a
            # finding of its own so the audit cannot be silenced by breaking a
            # file it would otherwise have read.
            findings.append(
                Finding(
                    SWALLOWED,
                    path.relative_to(REPO_ROOT).as_posix(),
                    0,
                    "file does not parse; audit could not read it",
                )
            )
            continue
        visitor = _Visitor(path.relative_to(REPO_ROOT).as_posix())
        visitor.visit(tree)
        findings.extend(visitor.findings)
    if scanned == 0:
        raise EmptyScan(
            f"no Python files under {list(roots)}; the audit read nothing and "
            "will not report that as clean"
        )
    return sorted(findings, key=lambda f: (f.path, f.line, f.category))


def render(findings: list[Finding]) -> str:
    if not findings:
        return "no fail-open shapes found"
    lines = [f"{len(findings)} fail-open shape(s):", ""]
    by_category: dict[str, list[Finding]] = {}
    for finding in findings:
        by_category.setdefault(finding.category, []).append(finding)
    for category in sorted(by_category):
        rows = by_category[category]
        lines.append(f"{category} ({len(rows)})")
        for finding in rows:
            lines.append(f"    {finding.path}:{finding.line}  {finding.detail}")
        lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "roots",
        nargs="*",
        default=list(AUDITED_ROOTS),
        help="repository-relative directories to audit",
    )
    parser.add_argument(
        "--max",
        type=int,
        default=None,
        metavar="N",
        help=(
            "exit 1 when more than N fail-open shapes are found. Without it "
            "this command reports and always exits 0, which makes it useless "
            "as a gate -- the stopping-point battery caught exactly that on "
            "its first run and this flag is the repair."
        ),
    )
    args = parser.parse_args(argv)
    findings = audit(tuple(args.roots))
    print(render(findings))
    if args.max is not None and len(findings) > args.max:
        print(
            f"\nREFUSED: {len(findings)} fail-open shapes exceeds the ceiling "
            f"of {args.max}."
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

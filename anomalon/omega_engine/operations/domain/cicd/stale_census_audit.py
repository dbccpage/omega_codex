"""Find census literals: a live corpus counted at author time and written down.

A *census literal* is an assertion comparing something measured from the
repository against an integer typed into the test. `assert len(load_garden())
== 110` is the shape. It is not a weak assertion -- it is a very strong one,
about a number that stops being true.

This is the code-side face of `ESC-002-001`. That escalation has been about
figures in planning documents; the same defect in a test is worse, because a
planning figure merely misleads a reader while a test literal turns the
estate's own growth into a failing build. Seven assertions across three suites
were red on `origin/main` for twenty-five sprints for exactly this reason: two
skills were added, and four files that had written the garden's size into a
literal began reporting that growth as a defect.

The distinction this module draws, and the reason it is not
`techne-unfalsifiable-gate-auditor`:

    an unfalsifiable gate is a check that can never go red
    a census literal is a check that goes red for the wrong reason

They are opposite failures and neither detector finds the other.

**What is a finding and what is not.** A literal compared against a corpus
measurement is a finding. A literal compared against a fixture the test itself
built is not -- `assert len(parsed) == 3` over a three-line fixture is a
correct exact assertion, and the law asks for exactly that. The separator used
here is the *source of the left operand*, not the size of the right: a call
that reads the repository, versus a local name.

Because "reads the repository" is not decidable from a name, the scan is
deliberately conservative and reports its own denominator. It flags calls whose
name matches a corpus-reading vocabulary, and it reports how many comparisons
it examined so a reader can see the fraction the finding rests on. A detector
that reported `3 findings` without saying `of 412 comparisons examined` would
be the same shape as the budget gate that prints PASS over 5 skills of 112.

AuthorityEffect: None. This reports; it promotes nothing and repairs nothing.
Origin: anomalon/omega_engine/operations/domain/cicd (ESC-002-001)
Claim: urn:omega:operations:cicd:stale_census_audit:v1
Scope fence: Pure AST scanner detecting hardcoded corpus counts in tests; creates no execution authority.
"""

from __future__ import annotations

import argparse
import ast
import sys
from dataclasses import dataclass
from pathlib import Path

from anomalon.omega_engine.operations.domain.cicd.disk_binding import (
    require_text_reader,
    require_text_writer,
)

#: Callables whose result is a measurement of the repository rather than of a
#: fixture the test constructed. Extend deliberately: every name added here
#: widens what counts as a finding, and a name added carelessly turns a correct
#: exact assertion into a false positive.
CORPUS_READERS: frozenset[str] = frozenset(
    {
        "load_garden",
        "skill_packages",
        "all_host_markdown",
        "discover_skills",
        "admissible_substitutions",
        "actor_ids",
        "dossier_actor_ids",
        "graph_actor_ids",
        "measure_garden",
        "take_census",
        "audit_pairs",
        "garden_skills",
        "iter_skills",
        "read_skills",
    }
)

#: Attributes that name a count carried on a result object rather than computed
#: by a call -- `result.total_skills == 142`.
CORPUS_ATTRIBUTES: frozenset[str] = frozenset(
    {
        "total_skills",
        "total_agents",
        "total_workflows",
        "skills",
        "actors",
        "packages",
        "documents",
    }
)

#: Below this, an integer is far more likely to describe a fixture than a
#: corpus. Stated rather than tuned: the census literals this estate has
#: actually shipped were 110, 142, 204, 317, 488, 692 and 3497; its fixture
#: literals are single digits. Anything between is reported, because a
#: threshold that silently swallowed a real finding would be worse than noise.
CENSUS_FLOOR = 20


class StaleCensusError(RuntimeError):
    """Raised when the scan cannot run, rather than returning an empty result."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code


@dataclass(frozen=True, slots=True)
class CensusLiteral:
    """One comparison of a corpus measurement against a typed-in integer."""

    path: str
    line: int
    literal: int
    source: str
    test: str

    def render(self) -> str:
        return f"{self.path}:{self.line}  {self.source} == {self.literal}  [{self.test}]"


@dataclass(frozen=True, slots=True)
class CensusReport:
    """Findings and the denominator they were drawn from.

    `examined` is not decoration. A finding count without it cannot be told
    apart from a scan that opened nothing, which is the failure this estate
    has named in six separate sprints.
    """

    findings: tuple[CensusLiteral, ...]
    examined: int
    files: int

    @property
    def is_clean(self) -> bool:
        return not self.findings


def _enclosing_test(tree: ast.AST, node: ast.AST) -> str:
    """Name the test a node sits in, so a finding can be run in isolation."""
    best = "<module>"
    for candidate in ast.walk(tree):
        if not isinstance(candidate, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        end = getattr(candidate, "end_lineno", None)
        if end is None or not hasattr(node, "lineno"):
            continue
        if candidate.lineno <= node.lineno <= end:
            best = candidate.name
    return best


def _len_call_source(inner: ast.expr) -> str | None:
    if isinstance(inner, ast.Call):
        func = inner.func
        name = (
            func.id
            if isinstance(func, ast.Name)
            else (func.attr if isinstance(func, ast.Attribute) else "")
        )
        if name in CORPUS_READERS:
            return f"len({name}(...))"
    if isinstance(inner, ast.Name) and inner.id in CORPUS_ATTRIBUTES:
        return f"len({inner.id})"
    if isinstance(inner, ast.Attribute) and inner.attr in CORPUS_ATTRIBUTES:
        return f"len(...{inner.attr})"
    return None


def _corpus_source(node: ast.expr) -> str | None:
    """Return a label if this expression measures the repository, else None."""
    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "len"
        and node.args
    ):
        return _len_call_source(node.args[0])
    if isinstance(node, ast.Attribute) and node.attr in CORPUS_ATTRIBUTES:
        return f"...{node.attr}"
    return None


def _literal_finding_from_compare(
    tree: ast.AST, path: Path, node: ast.Compare
) -> CensusLiteral | None:
    left, right = node.left, node.comparators[0]
    for measured, literal in ((left, right), (right, left)):
        if not (isinstance(literal, ast.Constant) and isinstance(literal.value, int)):
            continue
        if isinstance(literal.value, bool) or literal.value < CENSUS_FLOOR:
            continue
        source = _corpus_source(measured)
        if source is not None:
            return CensusLiteral(
                path=path.as_posix(),
                line=node.lineno,
                literal=literal.value,
                source=source,
                test=_enclosing_test(tree, node),
            )
    return None


def scan_file(path: Path) -> tuple[list[CensusLiteral], int]:
    """Return this file's findings and the number of `==` comparisons examined."""
    try:
        tree = ast.parse(require_text_reader().read_text(str(path)))
    except (SyntaxError, UnicodeDecodeError) as error:
        raise StaleCensusError("UNPARSEABLE", f"{path}: {error}") from error

    findings: list[CensusLiteral] = []
    examined = 0
    for node in ast.walk(tree):
        if (
            isinstance(node, ast.Compare)
            and len(node.ops) == 1
            and isinstance(node.ops[0], ast.Eq)
        ):
            examined += 1
            finding = _literal_finding_from_compare(tree, path, node)
            if finding is not None:
                findings.append(finding)
    return findings, examined


def audit(roots: list[Path]) -> CensusReport:
    """Scan every test file under `roots`. Refuse an empty subject."""
    paths: list[Path] = []
    for root in roots:
        if not root.exists():
            continue
        paths.extend(sorted(root.rglob("test_*.py")))
    if not paths:
        raise StaleCensusError(
            "NO_TESTS_FOUND",
            f"no test_*.py under {[r.as_posix() for r in roots]}; "
            "an empty scan reports clean and proves nothing",
        )

    findings: list[CensusLiteral] = []
    examined = 0
    for path in paths:
        if "__pycache__" in path.parts:
            continue
        found, seen = scan_file(path)
        findings.extend(found)
        examined += seen
    return CensusReport(tuple(findings), examined, len(paths))


def finding_key(finding: CensusLiteral, repo_root: Path) -> str:
    """Identity of a finding, for the ratchet."""
    try:
        rel = Path(finding.path).resolve().relative_to(repo_root).as_posix()
    except ValueError:
        rel = finding.path
    return f"{rel}::{finding.test}::{finding.source}"


def load_baseline(path: Path) -> frozenset[str]:
    """Read recorded findings. A missing baseline is empty, not an error."""
    if not path.is_file():
        return frozenset()
    keys = {
        line.strip()
        for line in require_text_reader().read_text(str(path)).splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    }
    return frozenset(keys)


def ratchet(
    report: CensusReport, baseline: frozenset[str], repo_root: Path
) -> tuple[tuple[CensusLiteral, ...], tuple[CensusLiteral, ...]]:
    """Split findings into (new, known). Only `new` should fail a gate."""
    new: list[CensusLiteral] = []
    known: list[CensusLiteral] = []
    for finding in report.findings:
        (known if finding_key(finding, repo_root) in baseline else new).append(finding)
    return tuple(new), tuple(known)


def format_report(report: CensusReport) -> str:
    lines = ["=== CENSUS LITERAL AUDIT ==="]
    for finding in report.findings:
        lines.append("  " + finding.render())
    lines.append("")
    lines.append(
        f"{len(report.findings)} census literals in "
        f"{report.examined} equality comparisons across {report.files} files."
    )
    if report.is_clean:
        lines.append("PASS: no corpus measurement is compared against a typed-in count.")
    else:
        lines.append(
            "Each is a number that was true when written. Replace it with the "
            "property it stands for -- an independent oracle, or a pair whose "
            "movement names its own cause."
        )
    lines.append("AuthorityEffect: None")
    return "\n".join(lines)


def _configure_utf8_streams() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(encoding="utf-8", errors="replace")


def _build_census_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Find stale census literals in tests.")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument(
        "--path",
        action="append",
        default=None,
        help="Test root to scan; repeatable. Defaults to the estate's suites.",
    )
    parser.add_argument(
        "--baseline",
        type=Path,
        default=None,
        help="Shrink-only ratchet baseline file.",
    )
    parser.add_argument(
        "--write-baseline",
        action="store_true",
        help="Record the current findings to --baseline and exit 0.",
    )
    return parser


def _resolve_census_roots(raw_paths: list[str] | None, repo_root: Path) -> list[Path]:
    if raw_paths:
        return [Path(p) if Path(p).is_absolute() else repo_root / p for p in raw_paths]
    return [
        repo_root / "anomalon/omega_engine/operads" / "tests",
        repo_root / "anomalon/omega_engine/operations" / "tests",
        repo_root / "omega_engine_governance" / "tests",
    ]


def _write_census_baseline(
    report: CensusReport, baseline: Path | None, repo_root: Path
) -> int:
    if baseline is None:
        print("REFUSED [NO_BASELINE_PATH] --write-baseline needs --baseline")
        return 2
    lines = [
        "# Census literals recorded at the time this gate was installed.",
        "# Shrink-only: entries may be removed as they are repaired, and a",
        "# new literal not listed here fails the gate. Adding an entry by",
        "# hand widens the hole this file exists to close.",
        "",
    ]
    lines.extend(sorted(finding_key(f, repo_root) for f in report.findings))
    require_text_writer().write_text(str(baseline), "\n".join(lines) + "\n")
    print(f"recorded {len(report.findings)} findings to {baseline}")
    return 0


def _report_census_ratchet(
    report: CensusReport, baseline: Path, repo_root: Path
) -> int:
    new, known = ratchet(report, load_baseline(baseline), repo_root)
    print(f"\nratchet: {len(known)} known, {len(new)} new.")
    if new:
        print("New census literals -- these fail:")
        for finding in new:
            print("  " + finding.render())
        return 1
    print("PASS: no census literal beyond the recorded baseline.")
    return 0


def main(argv: list[str] | None = None) -> int:
    """Exit 0 when no census literal is found, 1 when any is, 2 on refusal."""
    _configure_utf8_streams()
    args = _build_census_parser().parse_args(argv)
    repo_root = Path(args.repo_root).resolve()
    roots = _resolve_census_roots(args.path, repo_root)

    try:
        report = audit(roots)
    except StaleCensusError as error:
        print(f"REFUSED [{error.code}] {error}")
        return 2

    if args.write_baseline:
        return _write_census_baseline(report, args.baseline, repo_root)

    print(format_report(report))
    if args.baseline is None:
        return 1 if not report.is_clean else 0
    return _report_census_ratchet(report, args.baseline, repo_root)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

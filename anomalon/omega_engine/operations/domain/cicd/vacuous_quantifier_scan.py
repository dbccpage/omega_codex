"""Find universal quantifiers that pass because nothing was examined.

`all(...)` over an empty collection is `True`. That is correct logic and a
recurring source of false green, because the claim "every X satisfies P" reads as
evidence when there were no X.

Four consecutive sprints produced one, each by a different mechanism:

===========  ==========================================================
sprint 028   48 tests, every one aimed at a `tmp_path` fixture
sprint 029   six epic gates nothing could turn red
sprint 030   soundness certified against an empty witness set
sprint 031   a universal quantifier over an empty edge set
===========  ==========================================================

The first two have tools (``epic_criteria_audit``, and the custody auditor's
inventory). The last two are the shape this module scans for: a quantifier in
source that is not guarded against the empty case.

What this module does NOT do
----------------------------

It does not decide whether an empty collection is a defect. Sometimes vacuous
truth is exactly right -- ground inertia in ``genesis.rs`` depends on it, where
an empty context family *must* make every pair equivalent. Deciding that is a
reviewer's judgement, and a tool claiming to make it would be the unfalsifiable
instrument this estate keeps finding.

It reports **unguarded quantifier sites** so a reviewer can decide each one, and
it counts guarded ones so the ratio is visible. A site is guarded when an
emptiness check appears in the same function.

AuthorityEffect: None. Counting quantifiers is not certifying a codebase.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:vacuous_quantifier_scan:v1
Scope fence: Pure AST diagnostic scanner for unguarded all()/any() calls; creates no execution authority.
"""

from __future__ import annotations

import ast
import sys
from dataclasses import dataclass
from pathlib import Path

from anomalon.omega_engine.operations.domain.cicd.disk_binding import require_text_reader

#: Builtins whose result over an empty iterable is vacuous or degenerate.
QUANTIFIERS = frozenset({"all", "any"})

#: Calls that establish a collection's size. `any` is deliberately absent: it is
#: itself a quantifier, not a guard against one.
GUARD_CALLS = frozenset({"len"})

#: Methods whose name asserts emptiness directly.
GUARD_METHODS = frozenset({"is_empty", "empty"})


class VacuousScanError(ValueError):
    """The scan cannot produce a verdict from what it was given."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"VACUOUS_SCAN_ERROR[{code}]: {detail}")
        self.code = code
        self.detail = detail


@dataclass(frozen=True, slots=True)
class QuantifierSite:
    """One `all()` or `any()` call, and whether its function guards emptiness."""

    path: str
    line: int
    function: str
    quantifier: str
    guarded: bool

    def render(self) -> str:
        state = "guarded  " if self.guarded else "UNGUARDED"
        return f"{state} {self.path}:{self.line} {self.function}() {self.quantifier}(...)"


def _call_is_guard(child: ast.Call) -> bool:
    func = child.func
    if isinstance(func, ast.Name) and func.id in GUARD_CALLS:
        return True
    if isinstance(func, ast.Attribute) and func.attr in GUARD_METHODS:
        return True
    return False


def _compare_has_empty_literal(child: ast.Compare) -> bool:
    for comparator in child.comparators:
        if isinstance(comparator, (ast.List, ast.Tuple, ast.Set)) and not comparator.elts:
            return True
    return False


def _node_is_emptiness_test(child: ast.AST) -> bool:
    if isinstance(child, ast.UnaryOp) and isinstance(child.op, ast.Not):
        return True
    if isinstance(child, ast.Call):
        return _call_is_guard(child)
    if isinstance(child, ast.Compare):
        return _compare_has_empty_literal(child)
    return False


def _is_emptiness_test(test: ast.AST) -> bool:
    """True when an `if` test asks whether a collection is empty.

    Recognised: `not items`, `len(items) == 0`, `len(items) < n`,
    `items.is_empty()`, `items == []`.

    The first draft matched any comparison against the constant `0` anywhere in
    the function. `all(x > 0 for x in items)` contains one, so every unguarded
    site reported itself guarded -- the scanner's own vacuous pass, caught by
    three of its tests.
    """
    nodes = tuple(ast.walk(test))
    if not nodes:
        return False
    return any(_node_is_emptiness_test(child) for child in nodes)


def _function_guards_emptiness(node: ast.AST) -> bool:
    """True when the function guards its collections against being empty.

    Only `if`, `while`, and assertion tests count. Looking anywhere in the body
    is what made the first draft useless -- the guard must be a *test*, not an
    incidental comparison inside the quantifier it is supposed to protect.
    """
    for child in ast.walk(node):
        if isinstance(child, (ast.If, ast.While)) and _is_emptiness_test(child.test):
            return True
        if isinstance(child, ast.Assert) and _is_emptiness_test(child.test):
            return True
    return False


def scan_source(path: str, source: str) -> list[QuantifierSite]:
    """Every quantifier site in one module, with its guard state."""
    try:
        tree = ast.parse(source)
    except SyntaxError as error:
        raise VacuousScanError("UNPARSEABLE", f"{path}: {error}") from error

    sites: list[QuantifierSite] = []
    for node in ast.walk(tree):
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        guarded = _function_guards_emptiness(node)
        for child in ast.walk(node):
            if (
                isinstance(child, ast.Call)
                and isinstance(child.func, ast.Name)
                and child.func.id in QUANTIFIERS
            ):
                sites.append(
                    QuantifierSite(
                        path=path,
                        line=child.lineno,
                        function=node.name,
                        quantifier=child.func.id,
                        guarded=guarded,
                    )
                )
    return sites


def scan_paths(paths: list[Path], repo_root: Path) -> list[QuantifierSite]:
    """Scan a set of Python files.

    Refuses an empty file list. Reporting that zero of zero modules contain an
    unguarded quantifier would itself be the vacuous pass this module is about,
    and shipping that would be embarrassing.
    """
    if not paths:
        raise VacuousScanError(
            "EMPTY_INVENTORY",
            "no Python files given; refusing to report 0 of 0 as scanned",
        )
    sites: list[QuantifierSite] = []
    for path in paths:
        try:
            source = require_text_reader().read_text(str(path))
        except OSError as error:
            raise VacuousScanError("UNREADABLE", f"{path}: {error}") from error
        relative = path.relative_to(repo_root).as_posix()
        sites.extend(scan_source(relative, source))
    return sites


def unguarded(sites: list[QuantifierSite]) -> list[QuantifierSite]:
    return [site for site in sites if not site.guarded]


def format_report(sites: list[QuantifierSite]) -> str:
    """Render a scan, leading with the unguarded sites."""
    if not sites:
        return (
            "Vacuous quantifier scan\n\nno all()/any() calls found\n"
            "AuthorityEffect: None"
        )
    bare = unguarded(sites)
    lines = ["Vacuous quantifier scan", ""]
    lines.extend(site.render() for site in bare)
    if not bare:
        lines.append("every quantifier site guards its empty case")
    lines.append("")
    lines.append(
        f"{len(sites) - len(bare)} of {len(sites)} quantifier sites guard emptiness; "
        f"{len(bare)} do not"
    )
    lines.append(
        "A vacuous truth is sometimes correct. Each unguarded site is a question "
        "for a reviewer, not a defect."
    )
    lines.append("AuthorityEffect: None")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """Report unguarded quantifier sites under a directory.

    Exit 0 always for the report itself; this is a diagnostic and is wired
    nowhere that could block a merge. `--strict` makes unguarded sites exit 1
    for a caller that wants that, which is a choice the caller makes explicitly.
    """
    import argparse

    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(description="Scan for vacuous quantifiers.")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument("--under", default="anomalon/omega_engine/operations/domain")
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    target = repo_root / args.under
    if not target.is_dir():
        print(f"VACUOUS_SCAN_ERROR[NO_TARGET]: {target}")
        return 2
    paths = sorted(target.rglob("*.py"))
    try:
        sites = scan_paths(paths, repo_root)
    except VacuousScanError as error:
        print(str(error))
        return 2
    print(format_report(sites))
    return 1 if (args.strict and unguarded(sites)) else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

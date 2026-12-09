#!/usr/bin/env python3
"""Python float contract gate for four packages. Shrink-only.

AuthorityEffect: None. The gate reports findings; it grants no standing.

The population is the non-test Python of these four packages:

  omega_engine_woland
  omega_engine_epistemic_immune_system
  omega_engine_prompt_civilization
  omega_engine_cognitive_operations

A test file is outside the population: any path with a ``tests`` part,
any ``test_*.py``, and any ``conftest.py``. Tests construct floats on
purpose to prove refusals, so counting them would make every refusal a
debt row (D-wo_010-3).

``ast`` counts three kinds:

  float_annotation  ``float`` in an argument, return or ``AnnAssign`` annotation
  float_call        a call whose function is the name ``float``
  float_literal     an ``ast.Constant`` whose value is a ``float``

``isinstance(v, float)`` and ``type(v) is float`` are not uses. They are
how code refuses a float. Strings and comments are not uses.

The contract is ``py_float_contract.json``. ``sealed`` rows are Jeremy's
(``APPROVER``, ``dbccpage``): only he adds or raises one. ``legacy_debt``
may only shrink. The gate starts with ``sealed`` empty (D-wo_010-1).

Findings, moved-file following and exit status are the shared checks from
``f64_contract_gate`` (``NEW_FLOAT``, ``STALE_DEBT``, ``CEILING_EXCEEDED``,
``DEBT_WIDENED``, ``SEALED_WIDENED``, ``SEALED_MALFORMED``; exit 0/1/2).

Usage::

    python anomalon/omega_engine/operations/use_cases/cicd/py_float_contract_gate.py --repo-root . --base origin/main
    ... --report     # list every counted file
    ... --shrink     # re-key moved files, lower legacy debt to what the tree needs (never raises)
"""

from __future__ import annotations

import argparse
import ast
import subprocess
import sys
from collections.abc import Iterable, Mapping
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.cicd.f64_contract_gate import (
    APPROVER,
    MAX_FILE_BYTES,
    ContractError,
    ContractSpec,
    _debt_totals,
    base_contract,
    check_ceiling,
    check_sealed_shape,
    check_stale,
    check_usage,
    check_widening,
    find_moves,
    follow_moves,
    git_confirms_move,
    load_contract,
    shrunk_contract,
    write_contract,
)

CONTRACT_NAME = "py_float_contract.json"
CONTRACT_REL = f"anomalon/omega_engine/operations/use_cases/cicd/{CONTRACT_NAME}"
SCHEMA = "omega.py_float_contract.v1"
KINDS: tuple[str, ...] = ("float_annotation", "float_call", "float_literal")
PACKAGES: tuple[str, ...] = (
    "omega_engine_woland",
    "omega_engine_epistemic_immune_system",
    "omega_engine_prompt_civilization",
    "omega_engine_cognitive_operations",
)
#: Legacy debt totals when this gate was introduced (sprint-wo_010, origin/main
#: 604da6b3). The contract may fall below these, never rise above. The planning
#: prototype on 10089f17d was 104 / 44 / 214; this tree is 104 / 45 / 223.
#: The difference is recorded in the sprint 1_issues folder.
LEGACY_DEBT_CEILING: Mapping[str, int] = {
    "float_annotation": 104,
    "float_call": 45,
    "float_literal": 223,
}
PY_SPEC = ContractSpec(
    contract_rel=CONTRACT_REL,
    schema=SCHEMA,
    kinds=KINDS,
    ceiling=LEGACY_DEBT_CEILING,
)

_ANNOTATION_NODES = (ast.FunctionDef, ast.AsyncFunctionDef)


def count_floats(source: str) -> dict[str, list[int]]:
    """Line numbers of each Python float use (only non-empty kinds)."""
    tree = ast.parse(source)
    found: dict[str, list[int]] = {}

    def add(kind: str, lineno: int) -> None:
        found.setdefault(kind, []).append(lineno)

    def annotation_names(node: ast.AST | None) -> None:
        if node is None:
            return
        for child in ast.walk(node):
            if isinstance(child, ast.Name) and child.id == "float":
                add("float_annotation", child.lineno)

    def visit(node: ast.AST) -> None:
        if isinstance(node, ast.Constant) and type(node.value) is float:
            add("float_literal", node.lineno)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            add("float_call", node.func.lineno)
        if isinstance(node, _ANNOTATION_NODES):
            args = node.args
            for arg in (*args.posonlyargs, *args.args, *args.kwonlyargs):
                annotation_names(arg.annotation)
            if args.vararg is not None:
                annotation_names(args.vararg.annotation)
            if args.kwarg is not None:
                annotation_names(args.kwarg.annotation)
            annotation_names(node.returns)
        elif isinstance(node, ast.AnnAssign):
            annotation_names(node.annotation)
        for child in ast.iter_child_nodes(node):
            visit(child)

    visit(tree)
    return found


def _is_test_path(rel: str) -> bool:
    path = Path(rel)
    return "tests" in path.parts or path.name.startswith("test_") or path.name == "conftest.py"


def tracked_python_files(root: Path) -> list[str]:
    result = subprocess.run(
        ["git", "ls-files", "-z", "--", *PACKAGES],
        cwd=root, capture_output=True, check=False,
    )
    if result.returncode != 0:
        raise ContractError(f"git ls-files failed: {result.stderr.decode(errors='replace').strip()}")
    files = []
    for rel in result.stdout.decode().split("\0"):
        if rel.endswith(".py") and not _is_test_path(rel):
            files.append(rel)
    return sorted(files)


def scan(root: Path, files: Iterable[str]) -> dict[str, dict[str, list[int]]]:
    usage: dict[str, dict[str, list[int]]] = {}
    for rel in files:
        path = root / rel
        if not path.is_file() or path.stat().st_size > MAX_FILE_BYTES:
            continue
        try:
            found = count_floats(path.read_text(encoding="utf-8", errors="replace"))
        except SyntaxError as exc:
            raise ContractError(f"{rel}: not Python ({exc})") from exc
        if found:
            usage[rel] = found
    return usage


def run_checks(
    root: Path, base: str | None, approve_sealed: bool
) -> tuple[list, dict, dict[str, str]]:
    tracked = tracked_python_files(root)
    usage = scan(root, tracked)
    confirm = git_confirms_move(root)
    written = load_contract(root, PY_SPEC)
    moves = find_moves(written, usage, set(tracked), confirm, PY_SPEC)
    contract = follow_moves(written, moves, PY_SPEC)
    old = base_contract(root, base, PY_SPEC) if base else None
    if old is not None:
        old = follow_moves(old, find_moves(old, usage, set(tracked), confirm, PY_SPEC), PY_SPEC)
    findings = [
        *check_sealed_shape(contract, PY_SPEC),
        *check_usage(contract, usage, PY_SPEC),
        *check_stale(contract, usage, PY_SPEC),
        *check_ceiling(contract, PY_SPEC),
        *check_widening(old, contract, approve_sealed, PY_SPEC),
    ]
    return findings, usage, moves


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="py_float_contract_gate", description=__doc__.split("\n")[0])
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    parser.add_argument("--base", help="compare the contract with this revision's merge base")
    parser.add_argument("--report", action="store_true", help="print the count for every file")
    parser.add_argument("--shrink", action="store_true", help="lower stale legacy debt, then check")
    parser.add_argument("--approve-sealed-widening", action="store_true",
                        help=f"Jeremy only ({APPROVER}): accept new or larger sealed entries")
    return parser


def main(argv: Iterable[str] | None = None) -> int:
    args = _parser().parse_args(list(argv) if argv is not None else None)
    root = args.repo_root.resolve()
    try:
        if args.shrink:
            tracked = tracked_python_files(root)
            usage = scan(root, tracked)
            contract = load_contract(root, PY_SPEC)
            moved = follow_moves(
                contract, find_moves(contract, usage, set(tracked), git_confirms_move(root), PY_SPEC),
                PY_SPEC,
            )
            write_contract(root, shrunk_contract(moved, usage, PY_SPEC), PY_SPEC)
        findings, usage, moves = run_checks(root, args.base, args.approve_sealed_widening)
        totals = _debt_totals(load_contract(root, PY_SPEC), PY_SPEC)
    except ContractError as exc:
        print(f"py_float_contract_gate: CONTRACT_ERROR {exc}", file=sys.stderr)
        return 2
    if args.report:
        for path, found in sorted(usage.items()):
            print(f"  {path}: " + ", ".join(f"{k}={len(v)}" for k, v in sorted(found.items())))
    for new, old in sorted(moves.items()):
        print(f"MOVED {old} -> {new}: debt follows the file; --shrink re-keys the contract")
    for finding in findings:
        print(finding.line())
    debt = ", ".join(f"{k}={totals[k]}" for k in KINDS)
    status = "FAIL" if findings else "PASS"
    print(
        f"py_float_contract_gate: {status}; {len(usage)} Python files use floats; "
        f"legacy debt {debt}"
    )
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())

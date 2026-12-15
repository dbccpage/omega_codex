"""The Woland domain performs no file IO.

AuthorityEffect: None. An AST scan of ``omega_engine_woland/domain/**`` for calls that read, write
or create files. ``OPEN_OFFENDERS`` is a ratchet, not a licence: a listed file keeps failing the
rule until its IO moves behind a port or into its caller, and the test then fails until the file is
removed from the list. A file not listed may not call any of these.
"""

from __future__ import annotations

import ast
from pathlib import Path

DOMAIN = Path(__file__).resolve().parents[1] / "domain"
IO_CALLS = frozenset(
    {"read_text", "read_bytes", "write_text", "write_bytes", "mkdir", "open", "touch", "unlink"}
)

#: Domain files that still call file IO, with the calls that remain. Delete a row when the IO moves.
OPEN_OFFENDERS: dict[str, tuple[str, ...]] = {}


def _io_calls(path: Path) -> tuple[str, ...]:
    found = []
    for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(node, ast.Call):
            func = node.func
            name = func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", None)
            if name in IO_CALLS:
                found.append(name)
    return tuple(sorted(found))


def _scan() -> dict[str, tuple[str, ...]]:
    scanned = {}
    for path in sorted(DOMAIN.rglob("*.py")):
        calls = _io_calls(path)
        if calls:
            scanned[path.relative_to(DOMAIN).as_posix()] = calls
    return scanned


def test_domain_files_call_no_file_io_beyond_the_open_offenders() -> None:
    assert _scan() == OPEN_OFFENDERS


def test_research_job_and_authorization_hold_no_io() -> None:
    for name in ("research/job.py", "research/authorization.py"):
        assert _io_calls(DOMAIN / name) == ()

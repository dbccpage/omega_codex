"""A test suite that cannot be collected is not coverage.

`.agents/operad/skill_compiler/tests/test_skill_compiler.py` guards the
OEWAS-006 budget gate with 26 tests and 4 subtests. Until `.agents/operad/`
carried a conftest, none of them ran from the repository root: the suite raised
`ModuleNotFoundError: No module named 'skill_compiler'` at COLLECTION, and no
runner in the tree referenced it by path either. Two independent fixes landed on
that gate (`6fceb7d40a`, `4f60acbd89`) with tests that the documented invocation
could not execute.

This file pins both halves of the fix:

  * canon collects -- so the conftest cannot be deleted silently;
  * the mirrors do NOT get one -- so the module-shadowing hazard that motivated
    the canon-only choice cannot reappear unnoticed.

The second half is the one worth stating plainly. `operad/` is mirrored to four
hosts. Four conftests would put four directories named `.../operad` on
`sys.path` in a single session; `import skill_compiler` binds once, to whichever
host was collected first, and the other three hosts' suites then exercise the
first host's modules while reporting green.

AuthorityEffect: None.
"""

from __future__ import annotations

import pathlib
import subprocess
import sys

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]

CANON_OPERAD = REPO_ROOT / "anomalon/omega_engine/operads" / "skill_operad"
CANON_CONFTEST = CANON_OPERAD / "conftest.py"
SKILL_COMPILER_SUITE = (
    CANON_OPERAD / "skill_compiler" / "tests" / "test_skill_compiler.py"
)

#: Runtime mirrors of the operad tree. Canon is `.agents/`.
MIRROR_HOSTS = (".claude", ".codex")


def test_the_guarded_suite_exists_where_this_file_says_it_does() -> None:
    """Anti-vacuity. Every assertion below is trivially true if the path moved.

    Mutation: point `SKILL_COMPILER_SUITE` at a nonexistent file and the
    collection test would pass on an empty run without this.
    """
    assert SKILL_COMPILER_SUITE.is_file(), SKILL_COMPILER_SUITE


def test_the_canonical_operad_tree_has_a_conftest() -> None:
    """Mutation: delete `.agents/operad/conftest.py` and this names it."""
    assert CANON_CONFTEST.is_file(), (
        "the canon operad conftest is gone; skill_compiler tests will stop "
        "collecting from the repository root"
    )


def test_the_conftest_appends_rather_than_prepends_its_path() -> None:
    """`domain/`, `application/`, `infrastructure/` live here.

    Prepending would let those generic names win a top-level import race, which
    is how `omega_engine_library/code/` once shadowed the stdlib `code` module.

    Mutation: change `sys.path.append` to `sys.path.insert(0, ...)` and this
    fails.
    """
    source = CANON_CONFTEST.read_text(encoding="utf-8")
    assert "sys.path.append" in source
    assert "sys.path.insert" not in source


@pytest.mark.parametrize("host", MIRROR_HOSTS)
def test_a_runtime_mirror_does_not_carry_an_operad_conftest(host: str) -> None:
    """The module-shadowing guard.

    Mutation: copy the conftest into `.claude/operad/` and this names that host.
    """
    mirror = REPO_ROOT / host / "operad"
    if not mirror.is_dir():
        return
    assert not (mirror / "conftest.py").exists(), (
        f"{host}/operad/conftest.py would put a second directory named "
        "'operad' on sys.path; 'import skill_compiler' then binds to whichever "
        "host pytest collected first"
    )


def test_the_skill_compiler_suite_collects_from_the_repository_root() -> None:
    """The regression itself, run the way the repository documents.

    A subprocess rather than an import: collection is what broke, and only a
    real pytest run with the repo root as cwd reproduces it. `--collect-only`
    keeps this fast and makes the assertion about collection specifically,
    not about the guarded tests passing.

    Mutation: delete the canon conftest and this fails with
    `ModuleNotFoundError: No module named 'skill_compiler'`.
    """
    completed = subprocess.run(
        [
            sys.executable,
            "-m",
            "pytest",
            str(SKILL_COMPILER_SUITE.relative_to(REPO_ROOT).as_posix()),
            "--collect-only",
            "--no-header",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
    )

    output = completed.stdout + completed.stderr

    assert completed.returncode == 0, output
    assert "ModuleNotFoundError" not in output

    # Matched against pytest's own collection-error wording, NOT the bare
    # substring "error". `--collect-only -q` prints every test id, so a naive
    # scan fails on any suite containing a test whose NAME says "error" --
    # which this one does, and which caught this assertion being too broad.
    assert "errors during collection" not in output.lower(), output
    assert "ERROR " not in output, output

    # Anti-vacuity: a run that collected nothing would satisfy every assertion
    # above. The suite's own test ids must actually appear.
    assert "test_skill_compiler.py::" in completed.stdout, completed.stdout

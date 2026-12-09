#!/usr/bin/env python3
"""Anti-vacuity tests for verify_merge.py.

Every check here must be shown able to report BOTH answers. A merge verifier that
can only say "present" is worse than no verifier: it manufactures confidence at
exactly the moment the operator is deciding whether work was lost.

So each arm is tested twice -- once where it must go green, once where it must go
red -- and the red case is a real path/identifier/deletion in this repository, not
a mock.

Run:  cd omega_engine/anomalon/omega_engine/operations && python -m pytest test_verify_merge.py -v
Requires network-free access to `origin/main` (run `git fetch` first).
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[2] / "use_cases" / "cicd" / "verify_merge.py"
REV = "HEAD"

sys.path.insert(0, str(SCRIPT.parent))
from anomalon.omega_engine.operations.use_cases.cicd.verify_merge import _git, paths_present, pr_state  # noqa: E402

# --- fixtures chosen from this repository's actual history -------------------
# present: the file whose absence was falsely reported, twice.
PRESENT_PATH = "src/App.tsx"
# removed: the Kaggle product, deleted from the main tree (CLAUDE.md, Product Organization).
REMOVED_PATH = "omega_engine/products/omega_engine_kaggle"
PRESENT_IDENT = "App"
# Assembled at runtime, NEVER present in any file as one literal.
#
# A sentinel asserting "this string appears nowhere in the repo" FALSIFIES ITSELF
# the moment the file containing it is committed. That is not hypothetical: the
# first version spelled the sentinel out, S1 merged, and `git grep origin/main`
# then found it -- inside the very test asserting its absence. The test went from
# always-red-when-broken to always-green.
#
# Splitting the literal is the whole point; do not "tidy" this back into one
# string. The pieces below are individually common enough to be meaningless.
ABSENT_IDENT = "".join(["Qq", "Sentinel", "Absent", "0000", "Zz"])


def run(*args: str) -> tuple[int, str]:
    p = subprocess.run(
        [sys.executable, str(SCRIPT), "--rev", REV, *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=SCRIPT.parent.parent.parent,
    )
    return p.returncode, p.stdout + p.stderr


# --- the rev:path guard ------------------------------------------------------

def test_guard_refuses_the_shape_that_caused_both_false_alarms():
    """`rev:path` must never reach git. MSYS rewrites it to `rev\\path;...`, exit 128."""
    with pytest.raises(ValueError, match="rev:path"):
        _git("cat-file", "-e", f"{REV}:{PRESENT_PATH}")


def test_guard_does_not_refuse_the_safe_form():
    """Anti-vacuity for the guard itself: it must let correct calls through."""
    code, out = _git("ls-tree", "-r", "--name-only", REV, "--", PRESENT_PATH)
    assert code == 0 and out.strip() != ""


# --- presence arm ------------------------------------------------------------

def test_presence_green_on_the_false_alarm_shape():
    """The exact probe that twice read as 'the work was lost' must NOT go red."""
    code, out = run("--files-only", "--path", PRESENT_PATH)
    assert code == 0, out


def test_presence_red_on_a_genuinely_absent_path():
    code, out = run("--files-only", "--path", PRESENT_PATH,
                    "--path", "omega_engine/no_such_file_qqq.md")
    assert code == 1, out
    assert "MISSING PATHS" in out


# --- deletion arm (direction matters) ----------------------------------------

def test_deletion_green_when_the_removal_landed():
    code, out = run("--deleted-path", REMOVED_PATH)
    assert code == 0, out
    assert "1/1 absent" in out


def test_deletion_red_when_the_file_survived():
    """A deletion PR has NOT landed while its target is still present.

    Checking presence here -- the naive reading -- would report a deletion PR as
    merged the moment it was opened.
    """
    code, out = run("--deleted-path", PRESENT_PATH)
    assert code == 1, out
    assert "DELETIONS THAT DID NOT LAND" in out


# --- content arm -------------------------------------------------------------

def test_identifier_green_when_the_symbol_landed():
    code, out = run("--path", PRESENT_PATH, "--identifier", PRESENT_IDENT)
    assert code == 0, out


def test_identifier_red_when_the_symbol_did_not_land():
    """Presence is not landing. A stale-branch squash merge keeps the file and
    drops the change; only a content check can see that."""
    code, out = run("--path", "CLAUDE.md", "--identifier", ABSENT_IDENT)
    assert code == 1, out
    assert "IDENTIFIERS NOT FOUND" in out


# --- refusals ----------------------------------------------------------------

def test_empty_check_refuses_rather_than_reporting_ok():
    """An OK over an empty path set is the vacuous verdict this tool exists to prevent."""
    code, out = run()
    assert code == 2, out
    assert "nothing to verify" in out


def test_unresolvable_revision_is_exit_2_not_exit_1():
    """'could not check' and 'genuinely missing' must not share an exit code."""
    p = subprocess.run(
        [sys.executable, str(SCRIPT), "--rev", "no/such/rev/qqq", "--path", "CLAUDE.md"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=SCRIPT.parent.parent.parent,
    )
    assert p.returncode == 2, p.stdout + p.stderr


# --- helpers -----------------------------------------------------------------

def test_paths_present_distinguishes_both_answers():
    """Also pins the CWD fix: pytest runs from oeops/, not the repo root.

    Pathspecs resolve against the CWD, so before `_git` pinned itself to the repo
    top level this returned False for EVERY path -- a total false-loss verdict from
    the tool built to prevent exactly that. Do not remove the cwd= argument.
    """
    got = paths_present(REV, [PRESENT_PATH, "omega_engine/no_such_file_qqq.md"])
    assert got[PRESENT_PATH] is True
    assert got["omega_engine/no_such_file_qqq.md"] is False


import shutil

_HAS_GH = shutil.which("gh") is not None
gh_only = pytest.mark.skipif(not _HAS_GH, reason="gh CLI unavailable")


@gh_only
def test_pr_state_splits_files_by_change_direction():
    """Deleted files must land in expect_absent, never expect_present."""
    try:
        st = pr_state(1889)  # merged; ADDED + MODIFIED only
    except RuntimeError as exc:
        pytest.skip(f"gh CLI unavailable or PR 1889 not found: {exc}")
    assert st["state"] == "MERGED"
    assert st["expect_present"]
    assert st["expect_absent"] == []


@gh_only
def test_deletion_pr_is_classified_as_deletions_not_missing_files():
    """Regression: PR #1904 deletes 28 files and modifies 5.

    The first version of pr_state tested `changeType == "REMOVED"`. GitHub's enum
    value is "DELETED"; REMOVED is not in it at all. All 28 deletions fell through
    to the else-branch, were asserted PRESENT, and a correctly-merged PR was
    reported as 28 MISSING PATHS -- this module's own headline failure mode.

    Ground truth, independent of gh:
        git diff --name-status 4d2aa0b8d2^1 4d2aa0b8d2  ->  28 D, 5 M
    """
    try:
        st = pr_state(1904)
    except RuntimeError as exc:
        pytest.skip(f"gh CLI unavailable or PR 1904 not found: {exc}")
    assert len(st["expect_absent"]) == 28, "deletions were not recognised as deletions"
    assert len(st["expect_present"]) == 5


def test_unknown_change_type_raises_instead_of_defaulting(monkeypatch):
    """The silent else-branch was the real defect, not the wrong string.

    A default that absorbs unrecognised values turns "I do not know what this is"
    into a confident answer. An unknown direction must refuse.
    """
    from anomalon.omega_engine.operations.use_cases.cicd import verify_merge as vm

    class _P:
        returncode = 0
        stdout = json.dumps({
            "state": "MERGED", "mergedAt": "x", "mergeCommit": {"oid": "deadbeefcafe"},
            "files": [{"path": "a.md", "changeType": "TELEPORTED"}],
        })
        stderr = ""

    monkeypatch.setattr(vm.subprocess, "run", lambda *a, **k: _P())
    with pytest.raises(RuntimeError, match="unrecognised changeType"):
        vm.pr_state(1)


def test_known_change_types_do_not_raise(monkeypatch):
    """Anti-vacuity: the refusal must not fire across the real enum."""
    from anomalon.omega_engine.operations.use_cases.cicd import verify_merge as vm

    every = sorted(vm._PRESENT_AFTER | vm._ABSENT_AFTER)

    class _P:
        returncode = 0
        stdout = json.dumps({
            "state": "MERGED", "mergedAt": "x", "mergeCommit": {"oid": "deadbeefcafe"},
            "files": [{"path": f"{c}.md", "changeType": c} for c in every],
        })
        stderr = ""

    monkeypatch.setattr(vm.subprocess, "run", lambda *a, **k: _P())
    st = vm.pr_state(1)
    assert len(st["expect_present"]) + len(st["expect_absent"]) == len(every)

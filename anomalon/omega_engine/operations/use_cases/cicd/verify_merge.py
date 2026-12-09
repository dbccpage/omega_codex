#!/usr/bin/env python3
"""Verify that a merge actually landed -- by CONTENT, on a revision, without `rev:path`.

WHY THIS EXISTS
---------------
A false "the work was lost" alarm has fired at least twice in this repository, and
the second time the warning was already written down in the operator's own notes.
It is worth stating the mechanism precisely, because the failure is narrow enough
to look intermittent and therefore trustworthy.

Under Git Bash (MSYS), an UNQUOTED `rev:path` argument whose path contains slashes
is read as a colon-separated POSIX path LIST and rewritten into Windows form:

    $ git cat-file -e origin/main:.agents/skills/github/SKILL.md
    fatal: Not a valid object name origin\\main;.agents\\skills\\github\\SKILL.md
    $ echo $?
    128

Three properties make this maximally deceptive:

  1. It does NOT fire on a root-level path -- `origin/main:CLAUDE.md` has no slash
     to convert, so it returns 0. Your first probe succeeds and the method looks
     sound.
  2. Quoting fixes it, so the same command "works" for whoever quotes by habit.
  3. With stderr suppressed the output is EMPTY and the exit code is nonzero --
     which is exactly what a genuinely deleted file looks like.

And this repository has a REAL squash-merge-reverts-your-work hazard on record,
so "the file is gone" is a plausible, previously-observed outcome. The false
alarm is indistinguishable from the true one at the point of observation.

THE RULE THIS TOOL ENFORCES
---------------------------
Never pass `rev:path` to git. This module uses only forms that keep the revision
and the path in SEPARATE argv slots:

    git ls-tree -r --name-only <rev> -- <path>     presence
    git ls-tree -r           <rev> -- <path>       blob sha, then
    git cat-file -p <sha>                          content, sha alone, no colon
    git grep -l <pattern> <rev> -- <path>          identifier search

PRESENCE IS NOT LANDING
-----------------------
A file can be present on a revision while the change you care about is absent --
that is precisely what a stale-branch squash merge produces. So `--identifier`
checks that named symbols appear in the content at that revision, not merely that
the paths exist. Files-only verification is available with `--files-only` and is
reported as the weaker claim it is.

DIRECTION IS NOT OPTIONAL
-------------------------
A PR that DELETES a file has landed when that path is ABSENT. Asking "is it
present?" about a deletion PR is the inverse question, and it answers YES from
the moment the PR is opened -- reporting the deletion as merged before it merged.
`--pr` therefore reads `changeType` from the GitHub API (ADDED / MODIFIED /
RENAMED / REMOVED) and asserts REMOVED paths absent. `--deleted-path` exposes the
same arm without needing `gh`.

`--pr` also refuses outright when the PR is not MERGED: verifying an unmerged PR
against `origin/main` measures nothing about whether it landed.

USAGE
-----
    python omega_engine/anomalon/omega_engine/operations/verify_merge.py --pr 1889
    python omega_engine/anomalon/omega_engine/operations/verify_merge.py --rev origin/main \\
        --path .agents/skills/github/SKILL.md \\
        --identifier SPECTRAL_OBSTRUCTION_SCOPE
    python omega_engine/anomalon/omega_engine/operations/verify_merge.py --deleted-path <path a PR removed>

Exit 0 = every required path present, every deletion absent, every identifier found.
Exit 1 = something genuinely did not land.
Exit 2 = the check could not be run (bad revision, unmerged PR, gh unavailable,
         nothing to verify). Distinct from exit 1 on purpose: "could not check"
         must never be readable as "checked and fine", nor as "work was lost".

Every arm is demonstrated red AND green in `test_verify_merge.py`.

AuthorityEffect: None. This reports; it promotes nothing.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys

# Argument shapes that MSYS rewrites. Passing any of these to git is the bug this
# module exists to prevent, so it refuses rather than trusting itself.
_FORBIDDEN_HINT = (
    "rev:path was passed to git. Under Git Bash this is rewritten to "
    "'rev\\path;...' and fails with exit 128, which is indistinguishable from a "
    "deleted file. Use `git ls-tree -r <rev> -- <path>` instead."
)


def _toplevel() -> str:
    """Repo root. Every git call runs here.

    Pathspecs after `--` resolve against the CWD, so calling this module from a
    subdirectory would report EVERY repo-relative path as absent -- a false "the
    work was lost" verdict, which is precisely the failure this module exists to
    prevent. Pinning the CWD is not a convenience; it closes that hole.
    """
    p = subprocess.run(
        ["git", "rev-parse", "--show-toplevel"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if p.returncode != 0:
        raise RuntimeError("not inside a git repository")
    return p.stdout.strip()


def _git(*args: str) -> tuple[int, str]:
    """Run git with argv kept separate, at the repo root. Refuses `rev:path` forms."""
    for a in args:
        if ":" in a and "/" in a and not a.startswith("-"):
            raise ValueError(f"{_FORBIDDEN_HINT}\n  offending argument: {a!r}")
    p = subprocess.run(
        ["git", *args], capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=_toplevel(),
    )
    return p.returncode, p.stdout


def rev_exists(rev: str) -> bool:
    code, _ = _git("rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}")
    return code == 0


def paths_present(rev: str, paths: list[str]) -> dict[str, bool]:
    """Presence of each path at `rev`. One ls-tree per path: unambiguous per-path answer."""
    out = {}
    for p in paths:
        code, stdout = _git("ls-tree", "-r", "--name-only", rev, "--", p)
        out[p] = code == 0 and stdout.strip() != ""
    return out


def identifiers_present(rev: str, idents: list[str], paths: list[str] | None) -> dict[str, list[str]]:
    """Files at `rev` containing each identifier. Empty list means the symbol did not land."""
    out = {}
    for ident in idents:
        args = ["grep", "-l", "--fixed-strings", ident, rev]
        if paths:
            args.extend(["--", *paths])
        code, stdout = _git(*args)
        # git grep exits 1 on "no match", which is a real answer, not an error.
        out[ident] = [ln.split(":", 1)[-1] for ln in stdout.splitlines() if ln.strip()] if code == 0 else []
    return out


# GitHub's PatchStatus enum, in full. Exhaustive on purpose: an unrecognised
# value is an ERROR below, never a silent default.
#
# The first version tested `changeType == "REMOVED"`. The real value is
# "DELETED" -- REMOVED is not in the enum at all. Every deleted file therefore
# fell through to the else-branch and was asserted PRESENT, so PR #1904 (28
# deletions, correctly merged) was reported as 28 MISSING PATHS: this module's
# own headline failure mode, reintroduced by a guessed string constant.
#
# The wrong constant was the visible bug. The silent `else` was the real one --
# a default branch that absorbs anything it does not recognise converts "I do
# not know what this is" into a confident answer.
_PRESENT_AFTER = {"ADDED", "MODIFIED", "CHANGED", "RENAMED", "COPIED"}
_ABSENT_AFTER = {"DELETED", "REMOVED"}   # REMOVED kept only as a defensive alias


def pr_state(number: int) -> dict:
    """PR merge state and per-file change direction.

    Direction matters. A PR that DELETES a file has landed when that path is
    ABSENT, not present -- checking presence would report a deletion PR as merged
    the moment it was opened. `changeType` gives this exactly; it is not inferred
    from line counts, and it is not defaulted when unrecognised.
    """
    p = subprocess.run(
        ["gh", "pr", "view", str(number), "--json", "files,state,mergedAt,mergeCommit"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if p.returncode != 0:
        raise RuntimeError(f"gh pr view {number} failed: {p.stderr.strip()}")
    d = json.loads(p.stdout)
    expect_present, expect_absent, unknown = [], [], []
    for f in d.get("files", []):
        ct = (f.get("changeType") or "").upper()
        if ct in _ABSENT_AFTER:
            expect_absent.append(f["path"])
        elif ct in _PRESENT_AFTER:
            expect_present.append(f["path"])
        else:
            unknown.append((f["path"], ct or "<missing>"))
    if unknown:
        listed = ", ".join(f"{p_} ({c})" for p_, c in unknown[:5])
        raise RuntimeError(
            f"unrecognised changeType from gh for PR {number}: {listed}. "
            f"Refusing to guess a direction -- guessing is exactly what made this "
            f"tool report a correctly-merged deletion PR as 28 missing files. "
            f"Add the value to _PRESENT_AFTER or _ABSENT_AFTER."
        )
    return {
        "state": d.get("state"),
        "merged_at": d.get("mergedAt"),
        "merge_commit": (d.get("mergeCommit") or {}).get("oid"),
        "expect_present": expect_present,
        "expect_absent": expect_absent,
    }


def _parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--rev", default="origin/main", help="revision to verify against")
    ap.add_argument("--pr", type=int, help="take the required path set from this PR")
    ap.add_argument("--path", action="append", default=[], help="required path (repeatable)")
    ap.add_argument("--deleted-path", action="append", default=[],
                    help="path a deletion was supposed to remove; must be ABSENT (repeatable)")
    ap.add_argument("--identifier", action="append", default=[],
                    help="symbol that must appear in the content (repeatable)")
    ap.add_argument("--files-only", action="store_true",
                    help="skip identifier checks and report the weaker claim explicitly")
    return ap


def _extend_from_pr(args, paths: list[str], expect_absent: list[str]) -> int | None:
    if not args.pr:
        return None
    try:
        state = pr_state(args.pr)
    except RuntimeError as err:
        print(f"error: {err}", file=sys.stderr)
        return 2
    paths += state["expect_present"]
    expect_absent += state["expect_absent"]
    if state["state"] != "MERGED":
        print(f"PR #{args.pr} is {state['state']}, not MERGED.")
        print("  Verifying against a revision it has not landed on answers nothing about "
              "whether it landed. Re-run after merge, or pass --rev <its branch>.")
        return 2
    print(f"PR #{args.pr}  MERGED {state['merged_at']}  merge {state['merge_commit'][:10]}")
    return None


def _surviving_deletions(rev: str, expect_absent: list[str]) -> list[str]:
    # A deletion has landed when the path is gone. Checking presence here would
    # report a deletion PR as merged the moment it was opened.
    if not expect_absent:
        return []
    still = paths_present(rev, expect_absent)
    return sorted(path for path, ok in still.items() if ok)


def _print_inventory(args, present, missing, expect_absent, survived, idents, checked_identifiers: bool) -> None:
    print(f"revision   {args.rev}")
    if present:
        print(f"paths      {len(present) - len(missing)}/{len(present)} present (expected present)")
    if expect_absent:
        print(f"deletions  {len(expect_absent) - len(survived)}/{len(expect_absent)} absent (expected absent)")
    if checked_identifiers:
        found = sum(1 for value in idents.values() if value)
        print(f"identifiers {found}/{len(idents)} found in content at {args.rev}")


def _print_named(header: str, rows: list[str]) -> None:
    if not rows:
        return
    print(header)
    for row in rows[:40]:
        print(f"  {row}")


def _print_problems(missing, survived, idents) -> list[str]:
    _print_named(f"\nMISSING PATHS ({len(missing)}):", missing)
    _print_named(f"\nDELETIONS THAT DID NOT LAND ({len(survived)}):", survived)
    absent = [key for key, value in idents.items() if not value]
    if absent:
        print(f"\nIDENTIFIERS NOT FOUND ({len(absent)}):")
        for key in absent:
            print(f"  {key}")
    return absent


def _print_ok(args, present, expect_absent, idents) -> None:
    # State the coverage denominator. "OK" over an empty path set is vacuous,
    # and "present" is a strictly weaker claim than "the change landed".
    checked = []
    if present:
        checked.append(f"{len(present)} path(s) present")
    if expect_absent:
        checked.append(f"{len(expect_absent)} deletion(s) absent")
    if idents:
        checked.append(f"{len(idents)} identifier(s) found in content")
    print(f"\nOK -- {', '.join(checked)}, at {args.rev}.")
    if present and (args.files_only or not args.identifier):
        print("     NOTE: presence is the weaker claim. Files can be present while the change "
              "is absent, which is exactly what a stale-branch squash merge produces. "
              "Pass --identifier to verify content.")


def main() -> int:
    args = _parser().parse_args()
    if not rev_exists(args.rev):
        print(f"error: revision {args.rev!r} does not resolve. Run `git fetch` first.",
              file=sys.stderr)
        return 2
    paths = list(args.path)
    expect_absent: list[str] = list(args.deleted_path)
    stopped = _extend_from_pr(args, paths, expect_absent)
    if stopped is not None:
        return stopped
    if not paths and not expect_absent:
        print("error: nothing to verify -- pass --pr or --path.", file=sys.stderr)
        return 2
    present = paths_present(args.rev, paths)
    missing = sorted(path for path, ok in present.items() if not ok)
    survived = _surviving_deletions(args.rev, expect_absent)
    idents: dict[str, list[str]] = {}
    checked_identifiers = bool(args.identifier and not args.files_only)
    if checked_identifiers:
        idents = identifiers_present(args.rev, args.identifier, None)
    _print_inventory(args, present, missing, expect_absent, survived, idents, checked_identifiers)
    absent = _print_problems(missing, survived, idents)
    if not missing and not absent and not survived:
        _print_ok(args, present, expect_absent, idents)
        return 0
    return 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as e:  # the rev:path guard
        print(f"error: {e}", file=sys.stderr)
        raise SystemExit(2)

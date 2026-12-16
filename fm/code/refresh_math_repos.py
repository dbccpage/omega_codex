"""Fast-forward five math checkouts, then copy their Lean files into fm/lean/Math.

Each checkout is fetched from its GitHub remote. A missing checkout is cloned. A
dirty tree, a checkout that is not on the remote default branch, or a history that
cannot fast-forward is left unchanged and is not copied.

Lean files already present under fm/lean/Math are updated when the refreshed source
differs. Lean files that are not there yet are added. OpenAI sources live under
lean/OAI and lean/ComparatorChallenges. Their ``import OAI.`` lines are written as
``import `` so they match this package. Another checkout does not overwrite a path
owned by an earlier source.
"""

from __future__ import annotations

import argparse
import os
import subprocess
from dataclasses import dataclass
from pathlib import Path

REPOS_ROOT = Path(r"C:\Users\a343o\source\repos")
MATH_ROOT = Path(__file__).resolve().parents[1] / "lean" / "Math"
SYNC_STATES = {"cloned", "fast-forwarded", "current"}


@dataclass(frozen=True)
class SourceRoot:
    """Lean tree inside a checkout and the directory that receives it under Math."""

    path: str
    dest: str


@dataclass(frozen=True)
class Repo:
    name: str
    url: str
    checkout: str
    sources: tuple[SourceRoot, ...]
    strip_import_prefix: str


REPOS = (
    Repo(
        "math-anthropic",
        "https://github.com/anthropics/formal-math.git",
        "math-anthropic",
        (SourceRoot(".", ""),),
        "",
    ),
    Repo(
        "math-deepmind-non-qm",
        "https://github.com/google-deepmind/formal-conjectures.git",
        "math-deepmind-non-qm/formal-conjectures",
        (SourceRoot(".", ""),),
        "",
    ),
    Repo(
        "math-deepmind-qm",
        "https://github.com/google-deepmind/formal-quantum-computation.git",
        "math-deepmind-qm/formal-quantum-computation",
        (SourceRoot(".", ""),),
        "",
    ),
    Repo(
        "math-openai",
        "https://github.com/openai/math.git",
        "math-openai/math",
        (
            SourceRoot("lean/OAI", ""),
            SourceRoot("lean/ComparatorChallenges", "ComparatorChallenges"),
        ),
        "OAI.",
    ),
    Repo(
        "math-todd866",
        "https://github.com/todd866/nine-fourths.git",
        "math-todd866/nine-fourths",
        (SourceRoot(".", ""),),
        "",
    ),
)


def subprocess_git(args, cwd):
    env = os.environ.copy()
    env["GIT_TERMINAL_PROMPT"] = "0"
    completed = subprocess.run(
        ["git", *args],
        cwd=cwd,
        check=False,
        capture_output=True,
        text=True,
        encoding="utf-8",
        env=env,
    )
    return completed.returncode, completed.stdout, completed.stderr


def _default_branch(git, checkout):
    code, out, _err = git(["rev-parse", "--abbrev-ref", "origin/HEAD"], checkout)
    if code == 0 and out.strip().startswith("origin/"):
        return out.strip().split("/", 1)[1]
    for candidate in ("main", "master"):
        code, _out, _err = git(["rev-parse", "--verify", "--quiet", f"refs/remotes/origin/{candidate}"], checkout)
        if code == 0:
            return candidate
    return None


def refresh_checkout(repo, repos_root, git):
    """Clone or fast-forward one checkout. Return a short status."""
    checkout = repos_root / repo.checkout
    if not checkout.exists():
        checkout.parent.mkdir(parents=True, exist_ok=True)
        code, _out, err = git(["clone", "--", repo.url, str(checkout)], repos_root)
        return "cloned" if code == 0 else "clone-failed: " + err.strip()
    if not (checkout / ".git").exists():
        return "not-a-checkout"
    code, out, err = git(["status", "--porcelain"], checkout)
    if code != 0:
        return "status-failed: " + err.strip()
    if out.strip():
        return "dirty"
    code, _out, err = git(["fetch", "origin"], checkout)
    if code != 0:
        return "fetch-failed: " + err.strip()
    branch = _default_branch(git, checkout)
    if branch is None:
        return "no-default-branch"
    code, head, err = git(["rev-parse", "--abbrev-ref", "HEAD"], checkout)
    if code != 0:
        return "head-failed: " + err.strip()
    if head.strip() != branch:
        return "not-default-branch"
    code, local, err = git(["rev-parse", "HEAD"], checkout)
    remote_code, remote, remote_err = git(["rev-parse", f"refs/remotes/origin/{branch}"], checkout)
    if code != 0 or remote_code != 0:
        return "rev-failed: " + (err or remote_err).strip()
    if local.strip() == remote.strip():
        return "current"
    code, _out, _err = git(["merge", "--ff-only", f"refs/remotes/origin/{branch}"], checkout)
    return "fast-forwarded" if code == 0 else "not-fast-forward"


def translate(text, prefix):
    """Normalize newlines and drop a leading import prefix such as ``OAI.``."""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    if not prefix:
        return text
    needle = "import " + prefix
    return "\n".join("import " + line[len(needle):] if line.startswith(needle) else line for line in text.split("\n"))


def _lean_files(root):
    if not root.is_dir():
        return
    for path in sorted(root.rglob("*.lean")):
        if not path.is_file() or path.is_symlink():
            continue
        if any(part in {".git", ".lake"} for part in path.parts):
            continue
        yield path


def _sync_source(repo, checkout, source, math, claimed, dry_run):
    root = checkout if source.path in {".", ""} else checkout / source.path
    counts = {"added": 0, "updated": 0, "unchanged": 0, "conflicts": 0, "unreadable": 0}
    if not root.is_dir():
        return counts
    for path in _lean_files(root):
        relative = path.relative_to(root).as_posix()
        dest_root = math / source.dest if source.dest else math
        dest = dest_root / relative
        key = dest.relative_to(math).as_posix()
        try:
            text = translate(path.read_text(encoding="utf-8"), repo.strip_import_prefix)
        except UnicodeError:
            counts["unreadable"] += 1
            continue
        if key in claimed and claimed[key] != text:
            counts["conflicts"] += 1
            continue
        if dest.is_file():
            current = translate(dest.read_text(encoding="utf-8"), "")
            if current == text:
                claimed[key] = text
                counts["unchanged"] += 1
                continue
            action = "updated"
        else:
            action = "added"
        claimed[key] = text
        counts[action] += 1
        if dry_run:
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8", newline="\n")
    return counts


def sync_checkout(repo, repos_root, math, claimed, dry_run):
    checkout = repos_root / repo.checkout
    totals = {"added": 0, "updated": 0, "unchanged": 0, "conflicts": 0, "unreadable": 0}
    for source in repo.sources:
        counts = _sync_source(repo, checkout, source, math, claimed, dry_run)
        for name, count in counts.items():
            totals[name] += count
    return totals


def _sync_repos(repos):
    """Copy the OpenAI tree before the other checkouts so it keeps existing Math paths."""
    return tuple(sorted(repos, key=lambda repo: (repo.strip_import_prefix == "", repo.name)))


def refresh_and_sync(repos_root, math_root, git, dry_run=False, repos=REPOS):
    """Refresh every checkout, then copy Lean files from the checkouts that moved cleanly."""
    lines = []
    states = {}
    for repo in repos:
        state = refresh_checkout(repo, repos_root, git)
        states[repo.name] = state
    claimed = {}
    for repo in _sync_repos(repos):
        state = states[repo.name]
        if state not in SYNC_STATES:
            lines.append(f"{repo.name} refresh={state} sync=skipped")
            continue
        counts = sync_checkout(repo, repos_root, math_root, claimed, dry_run)
        summary = " ".join(f"{name}={count}" for name, count in counts.items())
        lines.append(f"{repo.name} refresh={state} sync={summary}")
    return lines


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repos-root", type=Path, default=REPOS_ROOT)
    parser.add_argument("--math-root", type=Path, default=MATH_ROOT)
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--only", action="append", default=[], help="Refresh one named checkout. Repeat to select several.")
    args = parser.parse_args(argv)
    selected = REPOS
    if args.only:
        names = set(args.only)
        unknown = names - {repo.name for repo in REPOS}
        if unknown:
            raise SystemExit("unknown checkout: " + ", ".join(sorted(unknown)))
        selected = tuple(repo for repo in REPOS if repo.name in names)
    for line in refresh_and_sync(args.repos_root, args.math_root, subprocess_git, args.dry_run, selected):
        print(line)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

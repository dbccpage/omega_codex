"""Math refresh use case: refresh checkouts, check Lean files against fm/lean/Math, upsert, log history.

Behaviour is unchanged from the original ``fm/code/refresh_math_repos.py``; that script is
now a thin entrypoint over this module. Ports: ``GitRunner`` (git) and ``MathFiles``
(file access). Callers pass the ``MathFiles`` adapter; the entrypoint
``refresh_math_repos.py`` wires the local one so the original call signatures stay valid.
"""
from __future__ import annotations

import datetime as _dt

from lean_estate.domain.math_sync import (
    COUNT_NAMES,
    HISTORY_DIRNAME,
    LOCAL_SOURCE,
    REPOS,
    SYNC_STATES,
    blob_id,
    translate,
)


def _require(files):
    if files is None:
        raise ValueError("a MathFiles adapter is required")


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


def checkout_commit(repo, repos_root, git):
    code, out, _err = git(["rev-parse", "HEAD"], repos_root / repo.checkout)
    return out.strip() if code == 0 else ""


def local_roots(root, files=None):
    """Top-level module names of a Lean tree: its root files and directories holding Lean files."""
    _require(files)
    names = set()
    for path in files.lean_files(root):
        first = path.relative_to(root).parts[0]
        names.add(first.removesuffix(".lean"))
    return frozenset(names)


def _dest_root(repo, source, math):
    base = math / repo.namespace if repo.namespace else math
    return base / source.dest if source.dest else base


def _sync_source(repo, checkout, source, math, claimed, dry_run, history, commit, today, seen, files):
    root = checkout if source.path in {".", ""} else checkout / source.path
    counts = dict.fromkeys(COUNT_NAMES, 0)
    if not root.is_dir():
        return counts
    roots = local_roots(root, files) if repo.namespace else frozenset()
    dest_root = _dest_root(repo, source, math)
    for path in files.lean_files(root):
        dest = dest_root / path.relative_to(root).as_posix()
        key = dest.relative_to(math).as_posix()
        try:
            text = translate(files.read_text(path), repo.strip_import_prefix, repo.namespace, roots)
        except UnicodeError:
            counts["unreadable"] += 1
            continue
        if key in claimed and claimed[key] != text:
            counts["conflicts"] += 1
            continue
        seen.add(key)
        if dest.is_file():
            current = translate(files.read_text(dest), "")
            action = "unchanged" if current == text else "updated"
        else:
            action = "added"
        claimed[key] = text
        counts[action] += 1
        if history is not None:
            history.record(key, blob_id(text), repo.name, commit, today)
        if dry_run or action == "unchanged":
            continue
        files.write_text(dest, text)
    return counts


def sync_checkout(repo, repos_root, math, claimed, dry_run, history=None, commit="", today="", files=None):
    _require(files)
    checkout = repos_root / repo.checkout
    totals = dict.fromkeys(COUNT_NAMES, 0)
    seen = set()
    for source in repo.sources:
        counts = _sync_source(repo, checkout, source, math, claimed, dry_run, history, commit, today, seen, files)
        for name, count in counts.items():
            totals[name] += count
    if history is not None and totals["unreadable"] == 0:
        totals["removed_upstream"] = history.mark_removed(repo.name, seen, today)
    return totals


def _sync_repos(repos):
    """Copy the OpenAI tree before the other checkouts so it keeps existing Math paths."""
    return tuple(sorted(repos, key=lambda repo: (repo.strip_import_prefix == "", repo.name)))


def refresh_and_sync(repos_root, math_root, git, dry_run=False, repos=REPOS, history=None, today=None, files=None):
    """Refresh every checkout, then check and upsert Lean files from the ones that moved cleanly."""
    today = today or _dt.date.today().isoformat()  # noqa: DTZ011  (his local calendar date)
    lines = []
    states = {}
    for repo in repos:
        states[repo.name] = refresh_checkout(repo, repos_root, git)
    claimed = {}
    for repo in _sync_repos(repos):
        state = states[repo.name]
        if state not in SYNC_STATES:
            lines.append(f"{repo.name} refresh={state} sync=skipped")
            continue
        commit = checkout_commit(repo, repos_root, git) if history is not None else ""
        counts = sync_checkout(repo, repos_root, math_root, claimed, dry_run, history, commit, today, files)
        summary = " ".join(f"{name}={count}" for name, count in counts.items())
        lines.append(f"{repo.name} refresh={state} sync={summary}")
    return lines


def scan_math(math_root, history, today, files=None):
    _require(files)
    """Record every Lean file under Math, so local edits and older files enter the history."""
    counts = dict.fromkeys(("added", "updated", "unchanged"), 0)
    skip = {HISTORY_DIRNAME, ".lake"}
    for path in files.lean_files(math_root):
        key = path.relative_to(math_root).as_posix()
        if key.split("/", 1)[0] in skip:
            continue
        try:
            text = translate(files.read_text(path), "")
        except UnicodeError:
            continue
        entry = history.files.get(key)
        source = entry.get("source", LOCAL_SOURCE) if entry else LOCAL_SOURCE
        commit = entry.get("upstream_commit", "") if entry else ""
        counts[history.record(key, blob_id(text), source, commit, today)] += 1
    return "scan " + " ".join(f"{name}={count}" for name, count in counts.items())

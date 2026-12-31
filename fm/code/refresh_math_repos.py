"""Refresh the math checkouts, check their Lean files against fm/lean/Math, upsert, and log history.

Run one source with its switch, or every source with ``-full``:

    python fm/code/refresh_math_repos.py -math-constantterm
    python fm/code/refresh_math_repos.py -math-openai -dry-run
    python fm/code/refresh_math_repos.py -full
    python fm/code/refresh_math_repos.py -changed-since 2026-12-01

Refresh: each checkout under the repos folder is fetched and fast-forwarded. A missing
checkout is cloned. A dirty tree, a checkout off the remote default branch, or a history
that cannot fast-forward is left alone and nothing is copied from it.

Check and upsert: every Lean file of a refreshed checkout is compared with its path under
fm/lean/Math. Equal files are left as they are, different files are updated, new files
are added. A ``lakefile.lean`` is build configuration, not a module, and is never copied.
Nothing under Math is deleted. A path owned by an earlier source is never
overwritten by a later one (counted as a conflict).

Placement: OpenAI sources land at the Math root with ``import OAI.`` written as ``import``.
A source with a namespace lands under Math/<namespace>/ and its own imports get that prefix,
so ``import AbcConjecture.X`` from constantterm/gln becomes ``import Gln.AbcConjecture.X``.

History: fm/lean/Math/history/ holds one JSON shard per top-level directory (``_root`` for
files at the Math root). Each Lean path has its git blob hash, source, upstream commit,
``first_seen_date`` and ``last_updated_date`` (a type 1 slowly changing dimension: the date
moves only when the bytes change). A file that its source no longer ships gets
``upstream_removed_date`` and stays in Math. ``-changed-since`` lists paths whose
``last_updated_date`` is on or after a date: the queue for the AlephIR scrape.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

REPOS_ROOT = Path(r"C:\Users\a343o\source\repos")
MATH_ROOT = Path(__file__).resolve().parents[1] / "lean" / "Math"
HISTORY_DIRNAME = "history"
LOCAL_SOURCE = "omega_codex"
SYNC_STATES = {"cloned", "fast-forwarded", "current"}
COUNT_NAMES = ("added", "updated", "unchanged", "conflicts", "unreadable")


# --- Domain ------------------------------------------------------------------------------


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
    namespace: str = ""


REPOS = (
    Repo(
        "math-anthropic",
        "https://github.com/anthropics/formal-math.git",
        "math-anthropic",
        (SourceRoot(".", ""),),
        "",
    ),
    Repo(
        "math-constantterm",
        "https://github.com/constantterm/gln.git",
        "math-constantterm/gln",
        (SourceRoot(".", ""),),
        "",
        "Gln",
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


def blob_id(text):
    """Git blob hash of the UTF-8 bytes, the same hash ``git hash-object`` prints."""
    data = text.encode("utf-8")
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def shard_name(key, namespaces=()):
    """Shard for a Math-relative path: its top directory, or namespace/second directory."""
    parts = key.split("/")
    if len(parts) == 1:
        return "_root"
    if parts[0] in namespaces:
        return parts[0] + "/" + (parts[1] if len(parts) > 2 else "_root")
    return parts[0]


class History:
    """Per-path record of Math's Lean files. Loaded from and saved to JSON shards."""

    def __init__(self, root, namespaces=()):
        self.root = Path(root)
        self.namespaces = tuple(namespaces)
        self.files = {}
        self.dirty = set()

    @classmethod
    def load(cls, root, namespaces=()):
        history = cls(root, namespaces)
        if history.root.is_dir():
            for path in sorted(history.root.rglob("*.json")):
                data = json.loads(path.read_text(encoding="utf-8"))
                history.files.update(data.get("files", {}))
        return history

    def _touch(self, key):
        self.dirty.add(shard_name(key, self.namespaces))

    def record(self, key, blob, source, commit, today):
        """Upsert one path. Return added, updated or unchanged."""
        entry = self.files.get(key)
        if entry is None:
            self.files[key] = {
                "blob": blob,
                "source": source,
                "upstream_commit": commit,
                "first_seen_date": today,
                "last_updated_date": today,
            }
            self._touch(key)
            return "added"
        changed = False
        if entry.get("upstream_removed_date"):
            del entry["upstream_removed_date"]
            changed = True
        if entry.get("blob") != blob:
            entry.update(blob=blob, source=source, upstream_commit=commit, last_updated_date=today)
            changed = True
            state = "updated"
        else:
            state = "unchanged"
            if entry.get("source") == LOCAL_SOURCE and source != LOCAL_SOURCE:
                entry.update(source=source, upstream_commit=commit)
                changed = True
        if changed:
            self._touch(key)
        return state

    def mark_removed(self, source, seen, today):
        """Mark paths of a source that its checkout no longer ships. Return how many."""
        count = 0
        for key, entry in self.files.items():
            if entry.get("source") == source and key not in seen and not entry.get("upstream_removed_date"):
                entry["upstream_removed_date"] = today
                self._touch(key)
                count += 1
        return count

    def changed_since(self, date):
        return sorted(key for key, entry in self.files.items() if entry.get("last_updated_date", "") >= date)

    def save(self, everything=False):
        shards = {}
        for key, entry in self.files.items():
            shards.setdefault(shard_name(key, self.namespaces), {})[key] = entry
        targets = set(shards) if everything else self.dirty
        for name in sorted(targets):
            path = self.root / (name + ".json")
            path.parent.mkdir(parents=True, exist_ok=True)
            rows = shards.get(name, {})
            body = ",\n".join(
                "    " + json.dumps(key, ensure_ascii=False) + ": " + json.dumps(rows[key], ensure_ascii=False, sort_keys=True)
                for key in sorted(rows)
            )
            text = '{\n  "files": {\n' + body + ("\n" if body else "") + "  }\n}\n"
            path.write_text(text, encoding="utf-8", newline="\n")
        self.dirty.clear()


# --- Text translation --------------------------------------------------------------------

IMPORT_LINE = re.compile(r"^(\s*(?:(?:public|private|meta)\s+)*import\s+)(.*)$")


def translate(text, prefix, namespace="", local_roots=frozenset()):
    """Normalize newlines, drop an import prefix such as ``OAI.``, and namespace local imports."""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    if not prefix and not namespace:
        return text
    lines = text.split("\n")
    needle = "import " + prefix
    for index, line in enumerate(lines):
        if prefix and line.startswith(needle):
            line = "import " + line[len(needle):]
        if namespace:
            match = IMPORT_LINE.match(line)
            if match:
                head, rest = match.groups()
                code, sep, comment = rest.partition("--")
                tokens = re.split(r"(\s+)", code)
                tokens = [
                    namespace + "." + token if token and token.split(".", 1)[0] in local_roots else token
                    for token in tokens
                ]
                line = head + "".join(tokens) + sep + comment
        lines[index] = line
    return "\n".join(lines)


# --- Infrastructure ----------------------------------------------------------------------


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


def checkout_commit(repo, repos_root, git):
    code, out, _err = git(["rev-parse", "HEAD"], repos_root / repo.checkout)
    return out.strip() if code == 0 else ""


def _lean_files(root):
    if not root.is_dir():
        return
    for path in sorted(root.rglob("*.lean")):
        if not path.is_file() or path.is_symlink() or path.name == "lakefile.lean":
            continue
        if any(part in {".git", ".lake"} for part in path.relative_to(root).parts):
            continue
        yield path


def local_roots(root):
    """Top-level module names of a Lean tree: its root files and directories holding Lean files."""
    names = set()
    for path in _lean_files(root):
        first = path.relative_to(root).parts[0]
        names.add(first[:-5] if first.endswith(".lean") else first)
    return frozenset(names)


# --- Application -------------------------------------------------------------------------


def _dest_root(repo, source, math):
    base = math / repo.namespace if repo.namespace else math
    return base / source.dest if source.dest else base


def _sync_source(repo, checkout, source, math, claimed, dry_run, history, commit, today, seen):
    root = checkout if source.path in {".", ""} else checkout / source.path
    counts = dict.fromkeys(COUNT_NAMES, 0)
    if not root.is_dir():
        return counts
    roots = local_roots(root) if repo.namespace else frozenset()
    dest_root = _dest_root(repo, source, math)
    for path in _lean_files(root):
        dest = dest_root / path.relative_to(root).as_posix()
        key = dest.relative_to(math).as_posix()
        try:
            text = translate(path.read_text(encoding="utf-8"), repo.strip_import_prefix, repo.namespace, roots)
        except UnicodeError:
            counts["unreadable"] += 1
            continue
        if key in claimed and claimed[key] != text:
            counts["conflicts"] += 1
            continue
        seen.add(key)
        if dest.is_file():
            current = translate(dest.read_text(encoding="utf-8"), "")
            action = "unchanged" if current == text else "updated"
        else:
            action = "added"
        claimed[key] = text
        counts[action] += 1
        if history is not None:
            history.record(key, blob_id(text), repo.name, commit, today)
        if dry_run or action == "unchanged":
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8", newline="\n")
    return counts


def sync_checkout(repo, repos_root, math, claimed, dry_run, history=None, commit="", today=""):
    checkout = repos_root / repo.checkout
    totals = dict.fromkeys(COUNT_NAMES, 0)
    seen = set()
    for source in repo.sources:
        counts = _sync_source(repo, checkout, source, math, claimed, dry_run, history, commit, today, seen)
        for name, count in counts.items():
            totals[name] += count
    if history is not None and totals["unreadable"] == 0:
        totals["removed_upstream"] = history.mark_removed(repo.name, seen, today)
    return totals


def _sync_repos(repos):
    """Copy the OpenAI tree before the other checkouts so it keeps existing Math paths."""
    return tuple(sorted(repos, key=lambda repo: (repo.strip_import_prefix == "", repo.name)))


def refresh_and_sync(repos_root, math_root, git, dry_run=False, repos=REPOS, history=None, today=None):
    """Refresh every checkout, then check and upsert Lean files from the ones that moved cleanly."""
    today = today or _dt.date.today().isoformat()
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
        counts = sync_checkout(repo, repos_root, math_root, claimed, dry_run, history, commit, today)
        summary = " ".join(f"{name}={count}" for name, count in counts.items())
        lines.append(f"{repo.name} refresh={state} sync={summary}")
    return lines


def scan_math(math_root, history, today):
    """Record every Lean file under Math, so local edits and older files enter the history."""
    counts = dict.fromkeys(("added", "updated", "unchanged"), 0)
    skip = {HISTORY_DIRNAME, ".lake"}
    for path in _lean_files(math_root):
        key = path.relative_to(math_root).as_posix()
        if key.split("/", 1)[0] in skip:
            continue
        try:
            text = translate(path.read_text(encoding="utf-8"), "")
        except UnicodeError:
            continue
        entry = history.files.get(key)
        source = entry.get("source", LOCAL_SOURCE) if entry else LOCAL_SOURCE
        commit = entry.get("upstream_commit", "") if entry else ""
        counts[history.record(key, blob_id(text), source, commit, today)] += 1
    return "scan " + " ".join(f"{name}={count}" for name, count in counts.items())


# --- Command line ------------------------------------------------------------------------


def build_parser():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter, allow_abbrev=False
    )
    parser.add_argument("-full", "--full", action="store_true", help="Refresh every source, then scan all of Math.")
    for repo in REPOS:
        parser.add_argument("-" + repo.name, "--" + repo.name, action="store_true", help=f"Refresh {repo.url}.")
    parser.add_argument("-target", "--target", "--only", dest="targets", action="append", default=[],
                        help="Refresh one named source. Repeat to select several.")
    parser.add_argument("-scan", "--scan", action="store_true", help="Record every Lean file under Math in the history.")
    parser.add_argument("-changed-since", "--changed-since", metavar="YYYY-MM-DD",
                        help="Print Math paths whose last_updated_date is on or after this date, then stop.")
    parser.add_argument("-dry-run", "--dry-run", action="store_true", help="Report the check; write nothing.")
    parser.add_argument("-repos-root", "--repos-root", type=Path, default=REPOS_ROOT)
    parser.add_argument("-math-root", "--math-root", type=Path, default=MATH_ROOT)
    parser.add_argument("-history-root", "--history-root", type=Path, default=None)
    parser.add_argument("-today", "--today", default=None, help=argparse.SUPPRESS)
    return parser


def main(argv=None, git=subprocess_git):
    parser = build_parser()
    args = parser.parse_args(argv)
    names = {repo.name for repo in REPOS}
    unknown = set(args.targets) - names
    if unknown:
        parser.error("unknown source: " + ", ".join(sorted(unknown)))
    chosen = set(args.targets) | {repo.name for repo in REPOS if getattr(args, repo.name.replace("-", "_"))}
    selected = REPOS if args.full else tuple(repo for repo in REPOS if repo.name in chosen)
    history_root = args.history_root or args.math_root / HISTORY_DIRNAME
    namespaces = tuple(repo.namespace for repo in REPOS if repo.namespace)
    history = History.load(history_root, namespaces)
    if args.changed_since:
        for key in history.changed_since(args.changed_since):
            print(key)
        return 0
    if not selected and not args.scan:
        parser.print_help()
        return 2
    today = args.today or _dt.date.today().isoformat()
    if selected:
        for line in refresh_and_sync(args.repos_root, args.math_root, git, args.dry_run, selected, history, today):
            print(line)
    if args.full or args.scan:
        print(scan_math(args.math_root, history, today))
    if not args.dry_run:
        history.save()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

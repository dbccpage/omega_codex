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
from pathlib import Path

from lean_estate.domain.math_sync import (  # noqa: F401  (re-exported for callers and tests)
    COUNT_NAMES,
    HISTORY_DIRNAME,
    LOCAL_SOURCE,
    REPOS,
    SYNC_STATES,
    Repo,
    SourceRoot,
    blob_id,
    shard_name,
    translate,
)
from lean_estate.infrastructure.git_subprocess import subprocess_git
from lean_estate.infrastructure.history_repository import JsonShardHistory as History
from lean_estate.infrastructure.local_math_files import LocalMathFiles
from lean_estate.use_cases import refresh_math as _uc
from lean_estate.use_cases.refresh_math import (  # noqa: F401
    checkout_commit,
    refresh_checkout,
)

REPOS_ROOT = Path(r"C:\Users\a343o\source\repos")
MATH_ROOT = Path(__file__).resolve().parents[1] / "lean" / "Math"
_FILES = LocalMathFiles()

# This script is the entrypoint of the math refresh. The work lives in the lean_estate
# application (domain: lean_estate.domain.math_sync; use case: lean_estate.use_cases.refresh_math;
# persistence: lean_estate.infrastructure.history_repository). The wrappers below wire the
# local file adapter so the original call signatures keep working.


def local_roots(root):
    return _uc.local_roots(root, _FILES)


def sync_checkout(repo, repos_root, math, claimed, dry_run, history=None, commit="", today=""):
    return _uc.sync_checkout(repo, repos_root, math, claimed, dry_run, history, commit, today, _FILES)


def refresh_and_sync(repos_root, math_root, git, dry_run=False, repos=REPOS, history=None, today=None):
    return _uc.refresh_and_sync(repos_root, math_root, git, dry_run, repos, history, today, _FILES)


def scan_math(math_root, history, today):
    return _uc.scan_math(math_root, history, today, _FILES)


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
    today = args.today or _dt.date.today().isoformat()  # noqa: DTZ011  (his local calendar date)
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

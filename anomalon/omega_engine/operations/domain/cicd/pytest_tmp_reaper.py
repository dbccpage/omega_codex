"""Bound the pytest temporary-directory tree.

pytest keeps the three most recent ``pytest-<n>`` run directories under
``pytest-of-<user>/`` and deletes the rest. On Windows that deletion fails
silently often enough to matter: a read-only file, a path over the length
limit, or a handle still held by a crashed run leaves the directory behind, and
pytest does not retry it on the next run.

Left alone the tree only grows. This one reached **47.51 GB across 1,040,743
files** and filled the system disk, at which point nothing could run -- not the
tests, not git, not the tooling trying to diagnose it. That is a CI failure that
takes the whole machine with it, so the pruning is made explicit here rather
than left to a best-effort cleanup that is known to fail on this platform.

The policy is a *retention count*, not an age: a run directory belonging to a
failed test is worth keeping for inspection, and "the newest N" keeps the ones a
developer is most likely to still want.

Nothing in this module deletes anything outside a directory whose own name marks
it as a pytest scratch root -- see ``assert_reapable``. A reaper pointed at the
wrong directory is far worse than the disk it was meant to save.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:pytest_tmp_reaper:v1
Scope fence: Bounded pytest scratch-root retention policy and report; creates no execution authority.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from anomalon.omega_engine.operations.domain.rop import Err, Ok, Refusal, Result

#: pytest's own naming: ``pytest-of-<user>/pytest-<n>``.
BASE_NAME_PREFIX = "pytest-of-"
RUN_DIR_PATTERN = re.compile(r"^pytest-(\d+)$")

#: How many of the newest run directories survive a reap. pytest's own default
#: is 3; matching it means this module changes *whether* the policy is applied,
#: never what the policy is.
DEFAULT_KEEP = 3


class ReaperRefusal(ValueError):
    """The reaper was pointed somewhere it will not delete from."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"PYTEST_TMP_REAPER[{code}]: {detail}")
        self.code = code
        self.detail = detail


@dataclass(frozen=True, slots=True)
class ReapReport:
    """What a reap actually did.

    ``failed`` is carried rather than swallowed: a directory that could not be
    removed is the exact condition that produced the 47 GB tree, so a reap that
    quietly gave up would reproduce the original fault while reporting success.
    """

    removed: tuple[Path, ...]
    failed: tuple[tuple[Path, str], ...]
    kept: tuple[Path, ...]

    @property
    def reclaimed_count(self) -> int:
        return len(self.removed)

    def render(self) -> str:
        return (
            f"pytest tmp reap: removed={len(self.removed)} "
            f"failed={len(self.failed)} kept={len(self.kept)}"
        )


def assert_reapable(base: Path) -> None:
    """Refuse any directory not marked as a pytest scratch root."""
    if base.name.startswith(BASE_NAME_PREFIX):
        return
    raise ReaperRefusal(
        "NOT_A_PYTEST_BASE",
        f"{base} is not named {BASE_NAME_PREFIX}*; refusing to delete from it",
    )


def run_number(path: Path) -> int | None:
    """The integer in ``pytest-<n>``, or ``None`` if the name is not one.

    ``pytest-current`` and the various ``*currentbuild`` links are deliberately
    not run directories: they are pointers to one, and removing a pointer while
    keeping its target reclaims nothing.
    """
    match = RUN_DIR_PATTERN.match(path.name)
    return int(match.group(1)) if match else None


def run_directories(base: Path) -> list[tuple[int, Path]]:
    """Every numbered run directory under ``base``, newest run number first."""
    assert_reapable(base)
    if not base.is_dir():
        return []
    found: list[tuple[int, Path]] = []
    for child in base.iterdir():
        if not child.is_dir() or child.is_symlink():
            continue
        number = run_number(child)
        if number is not None:
            found.append((number, child))
    # Sorted by run number rather than mtime: an interrupted run can leave a
    # newer mtime on an older directory, and the number is what pytest itself
    # increments.
    return sorted(found, key=lambda pair: pair[0], reverse=True)


def stale_run_directories(
    base: Path, keep: int = DEFAULT_KEEP, limit: int | None = None
) -> list[Path]:
    """Run directories beyond the newest ``keep``, oldest first.

    Pure: it decides *what* would be deleted without deleting anything, so the
    policy is testable without a filesystem casualty.

    ``limit`` caps how many are offered at once. Oldest-first ordering means a
    capped reap drains a backlog from the end least likely to be wanted, and
    that a session never pays for more than ``limit`` deletions however far
    behind the tree has fallen.
    """
    if keep < 0:
        raise ReaperRefusal("NEGATIVE_KEEP", f"keep={keep}")
    stale = [path for _, path in run_directories(base)[keep:]]
    stale.reverse()
    if limit is not None:
        if limit < 0:
            raise ReaperRefusal("NEGATIVE_LIMIT", f"limit={limit}")
        stale = stale[:limit]
    return stale


def reap(
    base: Path,
    keep: int = DEFAULT_KEEP,
    remover: Callable[[Path], None] | None = None,
    limit: int | None = None,
) -> ReapReport:
    """Delete run directories beyond the newest ``keep``.

    A directory that cannot be removed is recorded and the reap continues: one
    locked run must not stop the other twenty from being reclaimed.

    A refusal is raised before a remover is required. An empty stale list does
    not need a remover. A non-empty stale list with no remover raises
    DOMAIN_DISK_REMOVER_UNBOUND.
    """
    stale = stale_run_directories(base, keep, limit)
    kept = tuple(path for _, path in run_directories(base)[:keep])
    if not stale:
        return ReapReport(removed=(), failed=(), kept=kept)
    if remover is None:
        raise RuntimeError("DOMAIN_DISK_REMOVER_UNBOUND")
    removed, failed = _delete_stale(stale, remover)
    return ReapReport(removed=tuple(removed), failed=tuple(failed), kept=kept)


def _delete_stale(
    stale: list[Path], remover: Callable[[Path], None]
) -> tuple[list[Path], list[tuple[Path, str]]]:
    removed: list[Path] = []
    failed: list[tuple[Path, str]] = []
    for path in stale:
        try:
            remover(path)
        except OSError as error:
            failed.append((path, str(error)))
        else:
            removed.append(path)
    return removed, failed


def default_base(tmp_root: Path, user: str) -> Path:
    """Where pytest puts this user's scratch tree."""
    return tmp_root / f"{BASE_NAME_PREFIX}{user}"


#: How many directories one test session will remove. A session creates exactly
#: one run directory, so removing up to two both holds the steady state and
#: drains a backlog, while bounding what any single session pays for. The 47 GB
#: tree took minutes to delete; a test run must never wait on that.
MAX_REAPS_PER_SESSION = 2


def reap_result(
    base: Path,
    keep: int = DEFAULT_KEEP,
    remover: Callable[[Path], None] | None = None,
    limit: int | None = None,
) -> Result[ReapReport, Refusal]:
    """Railway-Oriented wrapper over ``reap`` converting refusals to typed ``Err``."""
    try:
        return Ok(reap(base, keep=keep, remover=remover, limit=limit))
    except ReaperRefusal as refusal:
        return Err(
            Refusal(
                code=refusal.code,
                message=refusal.detail,
                locus="anomalon.omega_engine.operations.domain.cicd.pytest_tmp_reaper",
            )
        )
    except (OSError, RuntimeError, ValueError, TypeError) as exc:
        return Err(
            Refusal(
                code="REAP_ERROR",
                message=str(exc),
                locus="anomalon.omega_engine.operations.domain.cicd.pytest_tmp_reaper",
            )
        )


def _run_background_reap(
    outcome: dict[str, object],
    base: Path,
    keep: int,
    limit: int | None,
    remover: Callable[[Path], None] | None,
) -> None:
    try:
        outcome["report"] = reap(base, keep=keep, remover=remover, limit=limit)
    except (ReaperRefusal, OSError, RuntimeError, ValueError, TypeError) as exc:
        outcome["error"] = exc


def reap_in_background(
    base: Path,
    keep: int = DEFAULT_KEEP,
    limit: int | None = MAX_REAPS_PER_SESSION,
    remover: Callable[[Path], None] | None = None,
):
    """Start a bounded reap on a daemon thread and return it immediately."""
    import threading

    outcome: dict[str, object] = {"report": None, "error": None}
    thread = threading.Thread(
        target=_run_background_reap,
        args=(outcome, base, keep, limit, remover),
        name="pytest-tmp-reaper",
        daemon=True,
    )
    thread.reap_outcome = outcome  # type: ignore[attr-defined]
    thread.start()
    return thread

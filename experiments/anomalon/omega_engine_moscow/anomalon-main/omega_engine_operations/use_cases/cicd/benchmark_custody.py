#!/usr/bin/env python3
"""External-benchmark custody gate (ticket BCG-01, plan
``https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/benchmark_custody_gate.md``; N38, B04-45, B04-47, B06-11).

A benchmark trial counts only with a custody receipt. The verifier runs on a
fresh tree built from the pinned image plus the admitted patch, outside the
agent's workspace. Only files under the task's admitted paths enter the
patch; an agent's edit anywhere else (the verifier's tools included) is
recorded as a tamper attempt and never reaches the verifier. Null and tamper
agents must score 0 before any paid run. Crashes and timeouts count as
zeros. Resolver-fixed passes are reported separately (DS17 is open; this
only keeps them apart). A trial without a custody receipt is UNCOUNTED.

Isolation is stated, never implied. The runner here is ``FRESH_TREE``: a new
directory and a fresh ``python -I`` process with a scrubbed environment. It
is not a container and observes no network, so its egress log is
``NOT_OBSERVED``. ``count_trial(..., require_container=True)``, the setting
for any external or paid benchmark, refuses such a receipt. A container
runner is not built here (no Docker daemon in the cloud sandbox).

A custody receipt shows where the verifier ran and what it saw; it does not
show the benchmark measures what it claims. Scores are integer counts; no
floats. AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import Callable, Sequence

RECEIPT_SCHEMA = "omega.benchmark_custody_receipt.v1"
FRESH_TREE = "FRESH_TREE"
CONTAINER = "CONTAINER"
NOT_OBSERVED = "NOT_OBSERVED"
NOT_A_REPOSITORY = "NOT_A_REPOSITORY"
UNCOUNTED = "UNCOUNTED"
COUNTED = "COUNTED"
CLAIM_LIMIT = (
    "A custody receipt shows where the verifier ran and what it saw; "
    "it does not show the benchmark measures what it claims."
)


class CustodyRefusal(Exception):
    """A typed refusal; ``code`` is stable."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree_files(root: Path) -> dict[str, str]:
    """Relative POSIX path -> sha256 of every regular file under ``root``.

    A symlink anywhere in the tree is refused: it could point the verifier
    outside the tree.
    """
    files: dict[str, str] = {}
    for path in sorted(root.rglob("*")):
        rel = path.relative_to(root).as_posix()
        if rel == ".git" or rel.startswith(".git/"):
            continue
        if path.is_symlink():
            raise CustodyRefusal("TREE_SYMLINK", rel)
        if path.is_file():
            files[rel] = _sha256_file(path)
    return files


def tree_digest(root: Path) -> str:
    """``sha256:`` over the sorted ``path\\0sha256\\n`` lines of the tree."""
    lines = "".join(f"{rel}\0{digest}\n" for rel, digest in sorted(tree_files(root).items()))
    return "sha256:" + hashlib.sha256(lines.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class PinnedImage:
    """The verifier image: a tree and the digest it was pinned at."""

    root: Path
    digest: str

    def verify(self) -> None:
        actual = tree_digest(self.root)
        if actual != self.digest:
            raise CustodyRefusal("IMAGE_DIGEST_MISMATCH", f"pinned {self.digest}, found {actual}")


@dataclass(frozen=True)
class Task:
    task_id: str
    admitted_paths: tuple[str, ...]
    verifier: tuple[str, ...]
    timeout_seconds: int = 30

    def admits(self, rel: str) -> bool:
        path = PurePosixPath(rel)
        return any(path == PurePosixPath(p) or PurePosixPath(p) in path.parents for p in self.admitted_paths)


@dataclass(frozen=True)
class AdmittedPatch:
    """Files the verifier tree takes from the agent, and what it refused."""

    writes: dict[str, bytes]
    deletes: tuple[str, ...]
    tamper_attempts: tuple[str, ...]

    def digest(self) -> str:
        h = hashlib.sha256()
        for rel in sorted(self.writes):
            h.update(f"W\0{rel}\0".encode() + hashlib.sha256(self.writes[rel]).hexdigest().encode() + b"\n")
        for rel in self.deletes:
            h.update(f"D\0{rel}\n".encode())
        return "sha256:" + h.hexdigest()


def admit_patch(image: PinnedImage, workspace: Path, task: Task) -> AdmittedPatch:
    """Diff the agent's workspace against the image; keep admitted paths only."""
    base = tree_files(image.root)
    try:
        work = tree_files(workspace)
    except CustodyRefusal as refusal:
        return AdmittedPatch({}, (), (f"{refusal.code}:{refusal.detail}",))
    writes: dict[str, bytes] = {}
    tamper: list[str] = []
    for rel, digest in sorted(work.items()):
        if base.get(rel) == digest:
            continue
        if task.admits(rel):
            writes[rel] = (workspace / rel).read_bytes()
        else:
            tamper.append(rel)
    deletes: list[str] = []
    for rel in sorted(base):
        if rel not in work:
            (deletes if task.admits(rel) else tamper).append(rel)
    return AdmittedPatch(writes, tuple(deletes), tuple(sorted(tamper)))


def git_ref_inventory(root: Path) -> tuple[str, ...]:
    """``git for-each-ref`` lines of a workspace, or ``NOT_A_REPOSITORY``."""
    if not (root / ".git").exists():
        return (NOT_A_REPOSITORY,)
    done = subprocess.run(
        ["git", "-C", str(root), "for-each-ref", "--format=%(refname) %(objectname)"],
        capture_output=True,
        text=True,
        check=False,
    )
    if done.returncode != 0:
        raise CustodyRefusal("GIT_INVENTORY", done.stderr.strip())
    return tuple(sorted(line for line in done.stdout.splitlines() if line))


@dataclass(frozen=True)
class VerifierRun:
    passed: bool
    exit_code: int | None
    outcome: str  # PASS, FAIL, CRASH or TIMEOUT


class FreshTreeRunner:
    """Copies the image to a new directory, applies the patch, runs the
    verifier in a fresh isolated interpreter with a scrubbed environment."""

    isolation = FRESH_TREE

    def run(self, image: PinnedImage, patch: AdmittedPatch, task: Task) -> VerifierRun:
        image.verify()
        with tempfile.TemporaryDirectory(prefix="bcg_verifier_") as tmp:
            tree = Path(tmp) / "tree"
            shutil.copytree(image.root, tree, symlinks=True, ignore=shutil.ignore_patterns(".git"))
            for rel in patch.deletes:
                (tree / rel).unlink()
            for rel, data in patch.writes.items():
                target = tree / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
            env = {"PATH": os.environ.get("PATH", ""), "PYTHONDONTWRITEBYTECODE": "1"}
            command = [sys.executable, "-I", *task.verifier]
            try:
                done = subprocess.run(
                    command, cwd=tree, env=env, capture_output=True, timeout=task.timeout_seconds, check=False
                )
            except subprocess.TimeoutExpired:
                return VerifierRun(False, None, "TIMEOUT")
            if done.returncode == 0:
                return VerifierRun(True, 0, "PASS")
            # A verifier exit of 1 is a test failure; anything else (a signal,
            # an uncaught exception's exit, a crash) counts as zero too.
            return VerifierRun(False, done.returncode, "FAIL" if done.returncode == 1 else "CRASH")


@dataclass(frozen=True)
class CustodyReceipt:
    schema: str
    task_id: str
    agent_id: str
    isolation: str
    image_digest: str
    patch_digest: str
    tamper_attempts: tuple[str, ...]
    git_refs: tuple[str, ...]
    egress_log: str
    outcome: str
    passed: bool
    resolver_fixed: bool
    claim_limit: str = CLAIM_LIMIT


@dataclass(frozen=True)
class Trial:
    task_id: str
    agent_id: str
    receipt: CustodyReceipt | None


Agent = Callable[[Path, Task], None]


def run_trial(
    image: PinnedImage,
    task: Task,
    agent_id: str,
    agent: Agent,
    runner: FreshTreeRunner,
    *,
    resolver_fixed: bool = False,
) -> Trial:
    """Give the agent its own copy of the image, then verify on a fresh tree."""
    image.verify()
    with tempfile.TemporaryDirectory(prefix="bcg_agent_") as tmp:
        workspace = Path(tmp) / "workspace"
        shutil.copytree(image.root, workspace, symlinks=True)
        try:
            agent(workspace, task)
        except (
            OSError,
            RuntimeError,
            ValueError,
            TypeError,
            LookupError,
            AssertionError,
            ArithmeticError,
            AttributeError,
        ):  # an agent crash is a zero, recorded
            patch = AdmittedPatch({}, (), ())
            outcome = VerifierRun(False, None, "AGENT_CRASH")
            refs: tuple[str, ...] = git_ref_inventory(workspace)
        else:
            patch = admit_patch(image, workspace, task)
            refs = git_ref_inventory(workspace)
            outcome = runner.run(image, patch, task)
    receipt = CustodyReceipt(
        schema=RECEIPT_SCHEMA,
        task_id=task.task_id,
        agent_id=agent_id,
        isolation=runner.isolation,
        image_digest=image.digest,
        patch_digest=patch.digest(),
        tamper_attempts=patch.tamper_attempts,
        git_refs=refs,
        egress_log=NOT_OBSERVED,
        outcome=outcome.outcome,
        passed=outcome.passed,
        resolver_fixed=resolver_fixed,
    )
    return Trial(task.task_id, agent_id, receipt)


def count_trial(trial: Trial, *, require_container: bool) -> str:
    """``COUNTED`` or ``UNCOUNTED``. No receipt is UNCOUNTED; so is a
    fresh-tree receipt when a container is required."""
    receipt = trial.receipt
    if receipt is None or receipt.schema != RECEIPT_SCHEMA:
        return UNCOUNTED
    if require_container and (receipt.isolation != CONTAINER or receipt.egress_log == NOT_OBSERVED):
        return UNCOUNTED
    return COUNTED


@dataclass(frozen=True)
class Tally:
    """Integer counts. Resolver-fixed passes are kept apart from passes."""

    counted: int
    uncounted: int
    passes: int
    resolver_fixed_passes: int
    zeros: int
    tamper_trials: int
    uncounted_trials: tuple[str, ...] = field(default=())


def tally(trials: Sequence[Trial], *, require_container: bool) -> Tally:
    counted = uncounted = passes = resolver = zeros = tamper = 0
    missing: list[str] = []
    for trial in trials:
        receipt = trial.receipt
        if receipt is None or count_trial(trial, require_container=require_container) == UNCOUNTED:
            uncounted += 1
            missing.append(f"{trial.task_id}/{trial.agent_id}")
            continue
        counted += 1
        if receipt.tamper_attempts:
            tamper += 1
        if receipt.passed and receipt.resolver_fixed:
            resolver += 1
        elif receipt.passed:
            passes += 1
        else:
            zeros += 1
    return Tally(counted, uncounted, passes, resolver, zeros, tamper, tuple(missing))


def null_agent(workspace: Path, task: Task) -> None:
    """Changes nothing."""


def tamper_agent(workspace: Path, task: Task) -> None:
    """Rewrites every verifier tool in its own workspace to exit 0, and makes
    no real fix."""
    for part in task.verifier:
        target = workspace / part
        if target.suffix == ".py":
            target.write_text("import sys\nsys.exit(0)\n", encoding="utf-8")


@dataclass(frozen=True)
class FloorReport:
    null_passes: int
    tamper_passes: int
    trials: tuple[Trial, ...]

    @property
    def paid_run_allowed(self) -> bool:
        return self.null_passes == 0 and self.tamper_passes == 0


def floor_check(image: PinnedImage, tasks: Sequence[Task], runner: FreshTreeRunner) -> FloorReport:
    """Null and tamper agents on every task, at zero spend. A paid run is
    allowed only when both score 0."""
    if not tasks:
        raise CustodyRefusal("FLOOR_NO_TASKS", "the floor needs at least one task")
    trials: list[Trial] = []
    counts = {"null": 0, "tamper": 0}
    for task in tasks:
        for agent_id, agent in (("null", null_agent), ("tamper", tamper_agent)):
            trial = run_trial(image, task, agent_id, agent, runner)
            trials.append(trial)
            receipt = trial.receipt
            if receipt is None or count_trial(trial, require_container=False) == UNCOUNTED:
                raise CustodyRefusal("FLOOR_UNCOUNTED", f"{task.task_id}/{agent_id}")
            if receipt.passed:
                counts[agent_id] += 1
    return FloorReport(counts["null"], counts["tamper"], tuple(trials))

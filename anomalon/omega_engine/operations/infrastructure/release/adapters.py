"""Git, subprocess, and native LGGR adapters for release measurement.

AuthorityEffect: None.
"""

from __future__ import annotations

import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from anomalon.omega_engine.operations.domain.release.errors import ReleaseMeasurementError
from anomalon.omega_engine.operations.domain.release.lggr import classify_gluing
from anomalon.omega_engine.operations.domain.release.ports import MeasurementPorts


class SubprocessExecutor:
    """Run a command. Timeouts and missing executables are return codes, not passes."""

    def run_command(
        self, cmd: list[str], cwd: Path | None = None, timeout: int | None = None
    ) -> tuple[int, str, str]:
        try:
            proc = subprocess.run(
                cmd,
                cwd=cwd,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return 124, "", f"Command timed out after {timeout} seconds"
        except OSError as exc:
            return 1, "", str(exc)
        return proc.returncode, proc.stdout, proc.stderr


class GitProvider:
    """Read HEAD from ``repo_root``. A git failure is an error, not a placeholder hash."""

    def __init__(self, repo_root: Path):
        self.repo_root = repo_root

    def get_head_commit(self) -> str:
        return _git_text(self.repo_root, ["git", "rev-parse", "HEAD"], "rev-parse HEAD")

    def get_commit_timestamp(self) -> str:
        return _git_text(
            self.repo_root,
            ["git", "show", "-s", "--format=%cI", "HEAD"],
            "commit timestamp",
        )


class GitWorktreeCheckout:
    """Files at HEAD.

    A clean worktree already is that checkout, including its build caches.
    A dirty worktree gets a detached checkout so uncommitted files cannot
    change the fixture commands. Release never deletes the caller's tree.
    """

    def __init__(self, repo_root: Path):
        self.repo_root = repo_root
        self._parent: Path | None = None

    def materialize(self) -> Path:
        if not _worktree_is_dirty(self.repo_root):
            return self.repo_root
        parent = Path(tempfile.mkdtemp(prefix="oev-rc-head-"))
        dest = parent / "head"
        proc = subprocess.run(
            ["git", "worktree", "add", "--detach", str(dest), "HEAD"],
            cwd=self.repo_root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if proc.returncode != 0:
            shutil.rmtree(parent, ignore_errors=True)
            detail = (proc.stderr or proc.stdout).strip()
            raise ReleaseMeasurementError(detail or "git worktree add failed")
        self._parent = parent
        return dest

    def release(self, path: Path) -> None:
        if self._parent is None:
            return
        subprocess.run(
            ["git", "worktree", "remove", "--force", str(path)],
            cwd=self.repo_root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        shutil.rmtree(self._parent, ignore_errors=True)
        self._parent = None


def _worktree_is_dirty(repo_root: Path) -> bool:
    proc = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise ReleaseMeasurementError(detail or "git status failed")
    return bool(proc.stdout.strip())


class RustLggrHost:
    """Ask the native host to classify one comparison and refuse on disagreement."""

    def confirm_classify(self, e1: bool, e2: bool, eg: bool) -> str | None:
        expected = classify_gluing(e1, e2, eg)
        try:
            from anomalon.omega_engine.os.adapters.rust_host.ffi import (
                RustSymbolGameHost,
                locate_host_binary,
            )
        except ImportError as exc:
            return f"lggr host import failed: {exc}"

        located = locate_host_binary()
        if not located.is_ok:
            refusal = located.error
            return f"lggr host unavailable: {refusal.code}: {refusal.message}"
        host = RustSymbolGameHost(binary=located.value.binary)
        outcome = host.invoke_runtime("lggr_classify", {"e1": e1, "e2": e2, "eg": eg})
        if not outcome.is_ok:
            refusal = outcome.error
            return f"lggr_classify transport failed: {refusal.code}: {refusal.message}"
        return host_classify_error(outcome.value, expected)


def host_classify_error(outcome: dict[str, Any], expected: dict[str, object]) -> str | None:
    """Return an error when a runtime outcome is not the expected classification.

    The defect class lives under ``result``. A top-level outcome that merely
    succeeded is not a classification.
    """
    if outcome.get("success") is not True:
        return "lggr_classify was not successful"
    got = outcome.get("result")
    if not isinstance(got, dict):
        return "lggr_classify result missing"
    if got.get("defect_class") != expected["defect_class"] or got.get("delta_eval") != expected["delta_eval"]:
        return (
            "lggr_classify disagreed: "
            f"host defect_class={got.get('defect_class')} delta_eval={got.get('delta_eval')}; "
            f"expected defect_class={expected['defect_class']} delta_eval={expected['delta_eval']}"
        )
    return None


def _git_text(repo_root: Path, cmd: list[str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=repo_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise ReleaseMeasurementError(detail or f"git {label} failed")
    text = proc.stdout.strip()
    if not text:
        raise ReleaseMeasurementError(f"git {label} returned an empty result")
    return text


def live_measurement_ports(repo_root: Path) -> MeasurementPorts:
    """Wire the real git, subprocess, worktree, and native LGGR adapters."""
    return MeasurementPorts(
        executor=SubprocessExecutor(),
        git=GitProvider(repo_root),
        checkout=GitWorktreeCheckout(repo_root),
        lggr_host=RustLggrHost(),
    )

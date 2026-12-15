"""
--- yaml
title: git_ops
file_name: git_ops.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/git_ops.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Git Operations for Autonomous Skill Evolution.

Sprint 126: Provides safe, scoped git operations for the autoskill pipeline.
Only allows commits to skill directories (.claude/skills/ and .anomalon/skills/).
All other paths are hard-blocked to prevent rogue edits.

Usage:
    git_ops = GitOperations(repo_root=Path("/path/to/anomalon"))
    git_ops.commit_skill(
        path=".claude/skills/postgresql/skill.md",
        content="...",
        message="chore(autoskill): add connection pooling pattern",
    )
"""

from __future__ import annotations

import logging
import subprocess
from pathlib import Path, PurePosixPath
from typing import List

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

logger = logging.getLogger(__name__)

# Hard-coded allowed directories -- the ONLY paths autoskill may touch.
ALLOWED_SKILL_ROOTS = (
    ".claude/skills/",
    ".anomalon/skills/",
)

# Skill family graph -- when one skill changes, these are related.
# Keys are skill slugs; values are lists of related skill slugs.
SKILL_FAMILIES: dict[str, list[str]] = {
    # database family
    "postgresql": ["alembic-migration", "database-config"],
    "alembic-migration": ["postgresql", "database-config"],
    "database-config": ["postgresql", "alembic-migration"],
    # code-quality family
    "lint": ["code-review", "run-tests"],
    "code-review": ["lint", "run-tests"],
    "run-tests": ["lint", "code-review"],
    # sprint-workflow family
    "sprint-planning": ["sprint-review", "sprint-execution", "sprint-retrospective"],
    "sprint-review": ["sprint-planning", "sprint-execution", "sprint-retrospective"],
    "sprint-execution": ["sprint-planning", "sprint-review", "sprint-retrospective"],
    "sprint-retrospective": ["sprint-planning", "sprint-review", "sprint-execution"],
    # code-generation family
    "fastapi": ["pydantic-models", "async-patterns"],
    "pydantic-models": ["fastapi"],
    "async-patterns": ["fastapi"],
    # meta family
    "autoskill": ["improve-autoskill", "review-skills"],
    "improve-autoskill": ["autoskill", "review-skills"],
    "review-skills": ["autoskill", "improve-autoskill"],
    # git family
    "github": ["ci-cd", "code-review"],
    "ci-cd": ["github", "lint", "run-tests"],
    "commit": ["github", "ci-cd"],
}

GIT_TIMEOUT_SECONDS = 30


class GitError(Exception):
    """Raised when a git operation fails."""

    def __init__(self, message: str, returncode: int | None = None, stderr: str = ""):
        super().__init__(message)
        self.returncode = returncode
        self.stderr = stderr


class GitOperations:
    """Safe, scoped git operations for autonomous skill evolution.

    All write operations are restricted to ALLOWED_SKILL_ROOTS.
    """

    def __init__(self, repo_root: Path | None = None):
        if repo_root is None:
            # Default: 3 levels up from this file (backend/sdlc/git_ops.py -> repo root)
            repo_root = Path(__file__).parent.parent.parent.resolve()
        self.repo_root = repo_root

    # ------------------------------------------------------------------
    # Public API
    # ------------------------------------------------------------------

    def commit_skill(
        self,
        path: str,
        content: str,
        message: str,
    ) -> str:
        """Write content to a skill file and commit it.

        Args:
            path: Relative path from repo root (e.g. ".claude/skills/postgresql/skill.md").
            content: The new file content to write.
            message: Git commit message.

        Returns:
            The short SHA of the new commit.

        Raises:
            GitError: If the path is outside allowed directories or git fails.
        """
        self._validate_skill_path(path)

        abs_path = self.repo_root / path
        abs_path.parent.mkdir(parents=True, exist_ok=True)
        abs_path.write_text(content, encoding="utf-8")
        logger.info("Wrote skill file: %s (%d bytes)", path, len(content))

        self._run_git("add", str(path))
        self._run_git("commit", "-m", message)

        result = self._run_git("rev-parse", "--short", "HEAD")
        sha = result.stdout.strip()
        logger.info("Committed skill change: %s (%s)", message, sha)
        return sha

    def push_changes(self) -> str:
        """Push current branch to origin.

        Returns:
            stdout from git push.

        Raises:
            GitError: If push fails.
        """
        branch = self._current_branch()
        result = self._run_git("push", "origin", branch)
        logger.info("Pushed to origin/%s", branch)
        return result.stdout.strip()

    def detect_family(self, filepath: str) -> list[str]:
        """Given a skill filepath, return related skill file paths.

        Args:
            filepath: Relative path like ".claude/skills/postgresql/skill.md"

        Returns:
            List of relative paths to related skill files that exist on disk.
        """
        slug = self._slug_from_path(filepath)
        if slug is None:
            return []

        related_slugs = SKILL_FAMILIES.get(slug, [])
        related_paths: list[str] = []

        for related_slug in related_slugs:
            # Check both skill stores and both filename conventions
            for root in ALLOWED_SKILL_ROOTS:
                for filename in ("SKILL.md", "skill.md"):
                    candidate = f"{root}{related_slug}/{filename}"
                    abs_candidate = self.repo_root / candidate
                    if abs_candidate.is_file():
                        related_paths.append(candidate)
                        break

        return sorted(set(related_paths))

    def current_branch(self) -> str:
        """Return the current git branch name."""
        return self._current_branch()

    def has_uncommitted_skill_changes(self) -> list[str]:
        """Return list of uncommitted skill files (staged or unstaged)."""
        result = self._run_git("status", "--porcelain")
        changed: list[str] = []
        for line in result.stdout.splitlines():
            # Porcelain format: XY filename
            if len(line) < 4:
                continue
            filepath = line[3:].strip().strip('"')
            if self._is_allowed_path(filepath):
                changed.append(filepath)
        return changed

    # ------------------------------------------------------------------
    # Safety
    # ------------------------------------------------------------------

    def _validate_skill_path(self, path: str) -> None:
        """Hard block: only allow writes to skill directories."""
        if not self._is_allowed_path(path):
            msg = (
                f"BLOCKED: Path '{path}' is outside allowed skill directories. "
                f"Only paths under {ALLOWED_SKILL_ROOTS} are permitted."
            )
            logger.warning(msg)
            raise GitError(msg)

        # Prevent path traversal
        normalized = PurePosixPath(path).as_posix()
        if ".." in normalized:
            msg = f"BLOCKED: Path traversal detected in '{path}'."
            logger.warning(msg)
            raise GitError(msg)

    def _is_allowed_path(self, path: str) -> bool:
        """Check if a path is within allowed skill directories."""
        normalized = path.replace("\\", "/")
        return any(normalized.startswith(root) for root in ALLOWED_SKILL_ROOTS)

    # ------------------------------------------------------------------
    # Internals
    # ------------------------------------------------------------------

    def _run_git(self, *args: str) -> subprocess.CompletedProcess[str]:
        """Run a git command with timeout and error handling."""
        cmd = ["git", *args]
        try:
            result = subprocess.run(
                cmd,
                cwd=str(self.repo_root),
                capture_output=True,
                text=True,
                timeout=GIT_TIMEOUT_SECONDS,
                check=False,
            )
        except subprocess.TimeoutExpired as exc:
            msg = f"Git command timed out after {GIT_TIMEOUT_SECONDS}s: {' '.join(cmd)}"
            logger.error(msg)
            raise GitError(msg) from exc
        except FileNotFoundError as exc:
            msg = "Git executable not found. Is git installed and on PATH?"
            logger.error(msg)
            raise GitError(msg) from exc

        if result.returncode != 0:
            msg = f"Git command failed (rc={result.returncode}): {' '.join(cmd)}\n{result.stderr.strip()}"
            logger.error(msg)
            raise GitError(msg, returncode=result.returncode, stderr=result.stderr)

        return result

    def _current_branch(self) -> str:
        """Get current branch name."""
        result = self._run_git("rev-parse", "--abbrev-ref", "HEAD")
        return result.stdout.strip()

    def validate_families(self) -> Result[List[str], str]:
        """Validate that all skill families map to physical directories.

        Returns:
            Ok(list[str]): List of orphan skill slugs (defined in families but missing on disk).
                           Empty list means perfect lattice.
            Err(str): Verification failed (e.g. IO error).
        """
        orphans: List[str] = []
        try:
            for slug in SKILL_FAMILIES.keys():
                found = False
                for root in ALLOWED_SKILL_ROOTS:
                    # Check for directory existence
                    candidate = self.repo_root / root / slug
                    if candidate.is_dir():
                        found = True
                        break

                if not found:
                    orphans.append(slug)

            return Ok(orphans)
        except Exception as e:
            return Err(f"Lattice validation failed: {str(e)}")

    @staticmethod
    def _slug_from_path(filepath: str) -> str | None:
        """Extract skill slug from a filepath.

        ".claude/skills/postgresql/skill.md" -> "postgresql"
        ".anomalon/skills/autoskill/SKILL.md" -> "autoskill"
        """
        normalized = filepath.replace("\\", "/")
        for root in ALLOWED_SKILL_ROOTS:
            if normalized.startswith(root):
                remainder = normalized[len(root) :]
                parts = remainder.split("/")
                if parts:
                    return parts[0]
        return None

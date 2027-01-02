"""Read-only Git adapter implementing GitSourcePort."""

from __future__ import annotations

from pathlib import Path
import subprocess

from ..domain.errors import ErrorCode, ReaderIngestError
from ..domain.ports import GitTreeEntry
from ..domain.result import Err, Ok, Result
from ..domain.value_objects import GitRevision


class SubprocessGitSourceAdapter:
    """Reads committed Git objects from a local repository without mutating state."""

    def __init__(self, repo_root: Path) -> None:
        self._repo_root = repo_root.resolve()

    def _run_git(self, *args: str) -> Result[bytes, ReaderIngestError]:
        proc = subprocess.run(
            ["git", "-C", str(self._repo_root), *args],
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            stderr = proc.stderr.decode("utf-8", errors="replace").strip()
            return Err(
                ReaderIngestError(
                    code=ErrorCode.MISSING_GIT_OBJECT,
                    message=f"git {' '.join(args)} failed: {stderr}",
                )
            )
        return Ok(proc.stdout)

    def resolve_revision(self, ref: str) -> Result[GitRevision, ReaderIngestError]:
        res = self._run_git("rev-parse", "--verify", f"{ref}^{{commit}}")
        if res.is_err():
            return Err(
                ReaderIngestError(
                    code=ErrorCode.INVALID_REVISION,
                    message=f"Unable to resolve Git revision {ref!r}: {res.error.message}",
                )
            )
        sha = res.value.decode("utf-8", errors="replace").strip()
        return GitRevision.parse(sha)

    def is_path_dirty(self, path_prefix: str) -> Result[bool, ReaderIngestError]:
        res = self._run_git("status", "--porcelain", "--", path_prefix)
        if res.is_err():
            return Err(res.error)
        return Ok(bool(res.value.strip()))

    def list_tree(
        self, revision: GitRevision, path_prefix: str | None = None
    ) -> Result[dict[str, GitTreeEntry], ReaderIngestError]:
        args = ["ls-tree", "-r", "-l", "-z", revision.sha]
        if path_prefix:
            args.extend(["--", path_prefix])
        res = self._run_git(*args)
        if res.is_err():
            return Err(res.error)
        entries: dict[str, GitTreeEntry] = {}
        for raw_entry in res.value.split(b"\0"):
            if not raw_entry:
                continue
            info_part, _, name_part = raw_entry.partition(b"\t")
            if not name_part:
                continue
            info_fields = info_part.decode("utf-8", errors="replace").split()
            if len(info_fields) < 4 or info_fields[1] != "blob":
                continue
            path_str = name_part.decode("utf-8", errors="replace")
            entries[path_str] = GitTreeEntry(
                path=path_str,
                git_mode=info_fields[0],
                git_blob=info_fields[2],
                byte_size=int(info_fields[3]),
            )
        return Ok(entries)

    def read_file(
        self, revision: GitRevision, path: str
    ) -> Result[bytes, ReaderIngestError]:
        return self._run_git("show", f"{revision.sha}:{path}")

    def read_blob(self, git_blob: str) -> Result[bytes, ReaderIngestError]:
        return self._run_git("cat-file", "blob", git_blob)

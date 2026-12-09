"""Git I/O for committed blobs, commits, diffs, and staged paths.

The operations domain must not invoke git. Callers that need committed
bytes use this adapter, then hand the bytes to the domain.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/infrastructure/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:infrastructure:cicd:committed_byte_git_reader:v1
Scope fence: Concrete subprocess git adapter satisfying GitBlobReaderPort, GitStagedPathsPort, and GitReaderProtocol; creates no execution authority.
"""

from __future__ import annotations

import hashlib
import subprocess
from pathlib import Path
from typing import Optional, Union

from anomalon.omega_engine.operations.infrastructure.cicd.filesystem_text import (
    FilesystemTextReader,
)


class SubprocessGitReader:
    """Unified subprocess git object, commit, diff, and staged-path reader."""

    def __init__(self, repo_root: Path | None = None) -> None:
        self._repo_root = repo_root

    def _cwd(self, repo_root: Path | None = None) -> str | None:
        target = repo_root if repo_root is not None else self._repo_root
        return str(target) if target is not None else None

    def read_blob(self, spec: str, repo_root: Path) -> bytes:
        try:
            res = subprocess.run(
                ["git", "cat-file", "-p", spec],
                cwd=str(repo_root),
                capture_output=True,
                check=True,
            )
            return res.stdout
        except subprocess.CalledProcessError as err:
            raise FileNotFoundError(f"COMMITTED_BLOB_NOT_FOUND: {spec}") from err

    def cat_file(self, revision: str, file_path: str) -> bytes:
        git_path = str(file_path).replace("\\", "/")
        root = self._repo_root if self._repo_root is not None else Path.cwd()
        return self.read_blob(f"{revision}:{git_path}", root)

    def get_commit_oid(self, revision: str = "HEAD") -> str:
        return subprocess.run(
            ["git", "rev-parse", revision],
            cwd=self._cwd(),
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()

    def read_diff(self, base_rev: str, target_rev: str, repo_root: Path) -> str:
        res = subprocess.run(
            ["git", "diff", base_rev, target_rev],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=True,
        )
        return res.stdout

    def read_staged_paths(self, repo_root: Path) -> list[str]:
        out = subprocess.run(
            ["git", "diff", "--cached", "-z", "--name-only"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=True,
        )
        return [p.replace("\\", "/") for p in out.stdout.split("\0") if p]

    def show_toplevel(self) -> str:
        return subprocess.run(
            ["git", "rev-parse", "--show-toplevel"],
            cwd=self._cwd(),
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()


def get_committed_blob_bytes(
    repo_root: Union[str, Path],
    rev: str,
    relative_path: str,
    *,
    reader: Optional[SubprocessGitReader] = None,
) -> bytes:
    """Retrieve committed blob bytes for (rev, path) via git."""
    root_path = Path(repo_root).resolve()
    git_path = str(relative_path).replace("\\", "/")
    spec = f"{rev}:{git_path}"
    active_reader = reader if reader is not None else SubprocessGitReader(root_path)
    return active_reader.read_blob(spec, root_path)


def compute_committed_blob_sha256(
    repo_root: Union[str, Path],
    rev: str,
    relative_path: str,
    *,
    reader: Optional[SubprocessGitReader] = None,
) -> str:
    """SHA-256 of committed blob bytes read by git."""
    data = get_committed_blob_bytes(repo_root, rev, relative_path, reader=reader)
    return hashlib.sha256(data).hexdigest()


def bind_git_ports() -> SubprocessGitReader:
    """Register this adapter on the domain git ports. Does not run from domain code."""
    from anomalon.omega_engine.operations.domain.cicd.ports import (
        register_git_blob_reader_port,
        register_git_staged_paths_port,
    )

    reader = SubprocessGitReader()
    register_git_blob_reader_port(reader)
    register_git_staged_paths_port(reader)
    return reader


def run_packet_gate() -> int:
    """Wire git, then run the domain packet gate. Infrastructure failure is not admitted."""
    from anomalon.omega_engine.operations.domain.cicd.packet_gate import main as domain_main

    bind_git_ports()
    return domain_main(reader=FilesystemTextReader())


if __name__ == "__main__":
    import sys

    sys.exit(run_packet_gate())


__all__ = [
    "FilesystemTextReader",
    "SubprocessGitReader",
    "bind_git_ports",
    "compute_committed_blob_sha256",
    "get_committed_blob_bytes",
    "run_packet_gate",
]

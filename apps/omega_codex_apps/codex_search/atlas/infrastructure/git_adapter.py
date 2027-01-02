"""Git repository subprocess adapter implementing GitRepositoryPort."""

from __future__ import annotations

from contextlib import contextmanager
from pathlib import Path
import subprocess
from typing import Callable, Iterator, Tuple

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


class SubprocessGitRepository:
    """Read-only Git repository adapter backed by `git` subprocess calls."""

    def __init__(self, repo_root: Path) -> None:
        self._root = Path(repo_root)

    def resolve_commit(self, revision: str) -> Result[str, Refusal]:
        try:
            sha = subprocess.check_output(
                ["git", "rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}"],
                cwd=self._root,
                text=True,
            ).strip()
            return Ok(sha)
        except subprocess.CalledProcessError as exc:
            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"Failed to resolve Git revision {revision!r}: {exc}"))

    def read_blob(self, revision: str, path: str) -> Result[bytes, Refusal]:
        try:
            data = subprocess.check_output(["git", "-C", str(self._root), "show", f"{revision}:{path}"])
            return Ok(data)
        except subprocess.CalledProcessError as exc:
            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"Failed to read {revision}:{path}: {exc}"))

    def list_tree_blobs(
        self,
        revision: str,
        paths: tuple[str, ...] = (),
        include_sizes: bool = False,
    ) -> Result[dict[str, tuple[str, str, int]], Refusal]:
        cmd = ["git", "-C", str(self._root), "ls-tree", "-r"]
        if include_sizes:
            cmd.append("-l")
        cmd.extend(["-z", revision])
        if paths:
            cmd.append("--")
            cmd.extend(paths)
        try:
            raw = subprocess.check_output(cmd)
        except subprocess.CalledProcessError as exc:
            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"git ls-tree failed for {revision}: {exc}"))
        entries: dict[str, tuple[str, str, int]] = {}
        for entry in raw.split(b"\0"):
            if not entry:
                continue
            info, name = entry.decode("utf-8").split("\t", 1)
            fields = info.split()
            if include_sizes:
                mode, kind, oid, size_str = fields
                size = int(size_str)
            else:
                mode, kind, oid = fields
                size = 0
            if kind != "blob":
                return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"Unexpected Git entry at {name}: {kind}"))
            entries[name] = (mode, oid, size)
        return Ok(entries)

    def list_staged_files(self) -> Result[list[tuple[str, str, str, str]], Refusal]:
        try:
            data = subprocess.check_output(["git", "ls-files", "--stage", "-z"], cwd=self._root)
        except subprocess.CalledProcessError as exc:
            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"git ls-files failed: {exc}"))
        rows: list[tuple[str, str, str, str]] = []
        for entry in data.split(b"\0"):
            if not entry:
                continue
            info, path = entry.decode("utf-8").split("\t", 1)
            mode, oid, stage = info.split()
            rows.append((path, mode, oid, stage))
        return Ok(rows)

    def commit_epoch(self, revision: str) -> Result[int, Refusal]:
        try:
            raw = subprocess.check_output(
                ["git", "show", "-s", "--format=%ct", revision], cwd=self._root, text=True
            ).strip()
            return Ok(int(raw))
        except (subprocess.CalledProcessError, ValueError) as exc:
            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"Failed to read commit timestamp for {revision}: {exc}"))

    @contextmanager
    def open_snapshot_blobs(
        self, revision: str, *, regular_only: bool = False, nonregular_paths: set[str] | None = None
    ) -> Iterator[Result[Tuple[dict[str, bytes], Callable[[str], bytes]], Refusal]]:
        """Open a batch reader. Optionally report nonregular blob names from the same listing."""
        try:
            entries = subprocess.check_output(["git", "ls-tree", "-rz", revision], cwd=self._root)
        except subprocess.CalledProcessError as exc:
            yield Err(Refusal(AtlasErrorCode.GIT_ERROR, f"git ls-tree failed for {revision}: {exc}"))
            return
        blobs: dict[str, bytes] = {}
        if nonregular_paths is not None:
            nonregular_paths.clear()
        for entry in entries.split(b"\0"):
            if entry:
                meta, path = entry.split(b"\t", 1)
                mode, kind, oid = meta.split()
                if kind != b"blob":
                    continue
                if mode not in (b"100644", b"100755"):
                    if nonregular_paths is not None:
                        nonregular_paths.add(path.decode("utf-8"))
                    if regular_only:
                        continue
                blobs[path.decode("utf-8")] = oid
        with subprocess.Popen(
            ["git", "cat-file", "--batch"],
            cwd=self._root,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        ) as process:
            assert process.stdin is not None and process.stdout is not None

            def read_blob(path: str) -> bytes:
                oid = blobs[path]
                process.stdin.write(oid + b"\n")
                process.stdin.flush()
                got, kind, size = process.stdout.readline().split()
                data = process.stdout.read(int(size))
                if got != oid or kind != b"blob" or len(data) != int(size) or process.stdout.read(1) != b"\n":
                    raise ValueError(f"Invalid Git blob response for {path}")
                return data

            try:
                yield Ok((blobs, read_blob))
            finally:
                process.stdin.close()

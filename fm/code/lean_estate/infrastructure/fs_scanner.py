"""Deterministic, streaming walk of fm/lean (implements the ``LeanTreeScanner`` port).

Uses ``os.scandir`` with sorted entries, never follows directory symlinks, and skips
build and tool directories. Only ``.lean`` files are yielded; other files are counted.
Memory holds one directory listing at a time, not the tree.
"""
from __future__ import annotations

import os
from pathlib import Path

from lean_estate.domain.inventory import ROOT_SHARD, SPLIT_DIRS

EXCLUDED_DIRS = frozenset({".lake", ".git", "__pycache__", "_lean_tree", "_lean_batches"})


class FileSystemScanner:
    def __init__(self, root: Path, split_dirs=SPLIT_DIRS, excluded=EXCLUDED_DIRS):
        self.root = Path(root)
        self.split_dirs = tuple(split_dirs)
        self.excluded = frozenset(excluded)
        self._skipped = {"symlinked_dirs": [], "symlinked_files": [], "excluded_dirs": 0, "non_lean_files": 0}

    def _entries(self, rel: str):
        path = self.root / rel if rel else self.root
        with os.scandir(path) as it:
            return sorted(it, key=lambda e: e.name)

    def _join(self, rel: str, name: str) -> str:
        return f"{rel}/{name}" if rel else name

    def _walk(self, rel: str):
        """Yield ``(relpath, size)`` for every Lean file below ``rel``, sorted by path."""
        for entry in self._entries(rel):
            child = self._join(rel, entry.name)
            if entry.is_symlink():
                key = "symlinked_dirs" if entry.is_dir() else "symlinked_files"
                self._skipped[key].append(child)
                continue
            if entry.is_dir(follow_symlinks=False):
                if entry.name in self.excluded:
                    self._skipped["excluded_dirs"] += 1
                    continue
                yield from self._walk(child)
            elif entry.name.endswith(".lean"):
                yield child, entry.stat(follow_symlinks=False).st_size
            else:
                self._skipped["non_lean_files"] += 1

    def _files_here(self, rel: str):
        for entry in self._entries(rel):
            if entry.is_symlink() or not entry.is_file(follow_symlinks=False):
                continue
            child = self._join(rel, entry.name)
            if entry.name.endswith(".lean"):
                yield child, entry.stat(follow_symlinks=False).st_size
            else:
                self._skipped["non_lean_files"] += 1

    def _subdirs(self, rel: str):
        for entry in self._entries(rel):
            child = self._join(rel, entry.name)
            if entry.is_symlink():
                if entry.is_dir():
                    self._skipped["symlinked_dirs"].append(child)
                continue
            if entry.is_dir(follow_symlinks=False):
                if entry.name in self.excluded:
                    self._skipped["excluded_dirs"] += 1
                    continue
                yield child

    def shards(self):
        yield from self._shards_of("")

    def _shards_of(self, rel: str):
        key = f"{rel}/{ROOT_SHARD}" if rel else ROOT_SHARD
        yield key, self._files_here(rel)
        for sub in self._subdirs(rel):
            if sub in self.split_dirs:
                yield from self._shards_of(sub)
            else:
                yield sub, self._walk(sub)

    def read_bytes(self, relpath: str) -> bytes:
        return (self.root / relpath).read_bytes()

    def skipped(self) -> dict:
        data = dict(self._skipped)
        data["symlinked_dirs"] = sorted(data["symlinked_dirs"])
        data["symlinked_files"] = sorted(data["symlinked_files"])
        return data


def count_lean_files(root: Path, excluded=EXCLUDED_DIRS) -> tuple[int, int]:
    """Independent recount (``os.walk``) for reconciliation: ``(files, bytes)``."""
    files = total = 0
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = [d for d in dirnames if d not in excluded and not os.path.islink(os.path.join(dirpath, d))]
        for name in filenames:
            full = os.path.join(dirpath, name)
            if name.endswith(".lean") and not os.path.islink(full):
                files += 1
                total += os.path.getsize(full)
    return files, total

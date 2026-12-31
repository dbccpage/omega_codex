"""File repository for the inventory artifacts (implements the ``InventoryStore`` port).

Layout under the inventory root (``fm/lean``):

- ``_lean_tree.json``: the index (collections, shard list with digests, counts).
- ``_lean_tree/<shard>.jsonl.gz``: one JSON record per line, sorted by path, gzip with no
  timestamp. A shard whose uncompressed lines are unchanged is not rewritten, so a different
  zlib build on another machine does not churn the repository.
- ``_lean_processing.json`` and ``_lean_summary.json``.

All writes are deterministic (sorted, LF, UTF-8) and atomic (temp file then replace).
Shards are streamed: a shard is written record by record and read back one at a time.
"""
from __future__ import annotations

import gzip
import hashlib
import io
import json
import os
from pathlib import Path

from lean_estate.domain.inventory import LeanFileRecord

SHARD_DIR = "_lean_tree"
SHARD_SUFFIX = ".jsonl.gz"


def _dumps_line(data: dict) -> str:
    return json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n"


def _open_read(path: Path):
    return gzip.open(path, "rt", encoding="utf-8")


def _content_digest(path: Path) -> str | None:
    if not path.is_file():
        return None
    digest = hashlib.sha256()
    with gzip.open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 16), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _stream_lines(path: Path, rows):
    """Write ``rows`` as gzip JSONL, atomically. Return the sha256 of the uncompressed lines."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    digest = hashlib.sha256()
    with (
        tmp.open("wb") as raw,
        gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as packed,
        io.TextIOWrapper(packed, encoding="utf-8", newline="\n") as handle,
    ):
        for row in rows:
            line = _dumps_line(row)
            handle.write(line)
            digest.update(line.encode("utf-8"))
    value = digest.hexdigest()
    if _content_digest(path) == value:
        tmp.unlink()
    else:
        os.replace(tmp, path)
    return value


def dumps_document(data: dict) -> str:
    return json.dumps(data, ensure_ascii=False, indent=2) + "\n"


class JsonlInventoryStore:
    def __init__(self, root: Path, root_rel: str):
        self.root = Path(root)
        self.root_rel = root_rel
        self.shard_root = self.root / SHARD_DIR

    def _shard_path(self, shard: str) -> Path:
        return self.shard_root / (shard + SHARD_SUFFIX)

    def shard_file_rel(self, shard: str) -> str:
        return f"{self.root_rel}/{SHARD_DIR}/{shard}{SHARD_SUFFIX}"

    def iter_records(self, shard: str):
        path = self._shard_path(shard)
        if not path.is_file():
            return
        with _open_read(path) as handle:
            for line in handle:
                if line.strip():
                    yield LeanFileRecord.from_json(json.loads(line))

    def previous_shard(self, shard: str) -> dict[str, LeanFileRecord]:
        return {record.path: record for record in self.iter_records(shard)}

    def previous_shard_keys(self) -> list[str]:
        if not self.shard_root.is_dir():
            return []
        keys = []
        for path in self.shard_root.rglob("*" + SHARD_SUFFIX):
            if path.parent == self.shard_root and path.name.startswith("_duplicates"):
                continue
            keys.append(path.relative_to(self.shard_root).as_posix()[: -len(SHARD_SUFFIX)])
        return sorted(keys)

    def write_shard(self, shard: str, records) -> dict:
        tally = {"files": 0, "bytes": 0}

        def rows():
            for record in records:
                tally["files"] += 1
                tally["bytes"] += record.bytes
                yield record.to_json()

        digest = _stream_lines(self._shard_path(shard), rows())
        return {"shard": shard, "file": self.shard_file_rel(shard), **tally, "sha256": digest}

    def remove_shard(self, shard: str) -> None:
        path = self._shard_path(shard)
        if path.is_file():
            path.unlink()

    def write_lines(self, name: str, rows) -> dict:
        """Write a JSONL side file (for example the duplicate groups) under the shard dir."""
        count = 0

        def counted():
            nonlocal count
            for row in rows:
                count += 1
                yield row

        digest = _stream_lines(self.shard_root / name, counted())
        return {"file": f"{self.root_rel}/{SHARD_DIR}/{name}", "rows": count, "sha256": digest}

    def write_json(self, name: str, data: dict) -> str:
        path = self.root / name
        text = dumps_document(data)
        tmp = path.with_name(path.name + ".tmp")
        tmp.write_text(text, encoding="utf-8", newline="\n")
        os.replace(tmp, path)
        return hashlib.sha256(text.encode("utf-8")).hexdigest()

    def read_json(self, name: str) -> dict | None:
        path = self.root / name
        if not path.is_file():
            return None
        return json.loads(path.read_text(encoding="utf-8"))

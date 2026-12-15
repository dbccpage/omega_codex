"""Content-bound directory hashing and undo archives for OEARS packages.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import tarfile
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
from typing import Any, Iterable

from omega_engine_woland.infrastructure.research.tree_hash import (
    SnapshotError,
    canonical_mutation_target as _canonical_mutation_target,
    iter_files as _iter_files,
    tree_sha256,
)


def write_undo_tarball(root: Path | str, dest: Path | str) -> Path:
    root_p = Path(root).resolve()
    dest_p = Path(dest)
    dest_p.parent.mkdir(parents=True, exist_ok=True)
    with tarfile.open(dest_p, "w:gz") as tar:
        for f in _iter_files(root_p):
            tar.add(f, arcname=f.relative_to(root_p).as_posix())
    return dest_p


def _restore_members(tar: tarfile.TarFile, root: Path) -> None:
    """Write regular members under root. Refuse links and paths that leave root."""

    root_resolved = root.resolve()
    for member in tar.getmembers():
        name = member.name.replace("\\", "/")
        if member.issym() or member.islnk() or member.isdev() or member.isfifo():
            raise SnapshotError(f"undo tarball member refused: {name}")
        parts = PurePosixPath(name).parts
        if not parts or name.startswith("/") or any(part in {"", ".", ".."} for part in parts):
            raise SnapshotError(f"undo tarball path escapes root: {name}")
        dest = root_resolved.joinpath(*parts)
        try:
            dest.resolve().relative_to(root_resolved)
        except ValueError as error:
            raise SnapshotError(f"undo tarball path escapes root: {name}") from error
        if member.isdir():
            dest.mkdir(parents=True, exist_ok=True)
            continue
        if not member.isfile():
            raise SnapshotError(f"undo tarball member refused: {name}")
        source = tar.extractfile(member)
        if source is None:
            raise SnapshotError(f"undo tarball member empty: {name}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("wb") as handle:
            while True:
                chunk = source.read(1024 * 1024)
                if not chunk:
                    break
                handle.write(chunk)


def restore_undo_tarball(tarball: Path | str, paper_root: Path | str) -> None:
    root_p = Path(paper_root).resolve()
    tar_p = Path(tarball)
    if not tar_p.is_file():
        raise SnapshotError(f"undo tarball missing: {tar_p}")
    if not root_p.is_dir():
        raise SnapshotError(f"paper_root not a directory: {root_p}")
    for f in list(_iter_files(root_p)):
        f.unlink(missing_ok=True)
    with tarfile.open(tar_p, "r:gz") as tar:
        _restore_members(tar, root_p)


@dataclass(frozen=True)
class SnapshotRecord:
    snapshot_id: str
    job_id: str
    stage_id: str
    pre_tree_hash: str
    post_tree_hash: str
    undo_tarball_path: str
    created_at_utc: str
    authority_effect: str = "None"
    schema_version: str = "omega.oears.snapshot.v0"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise SnapshotError("authority_effect must be None")
        if len(self.pre_tree_hash) != 64 or len(self.post_tree_hash) != 64:
            raise SnapshotError("tree hashes must be 64-char hex")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "snapshot_id": self.snapshot_id,
            "job_id": self.job_id,
            "stage_id": self.stage_id,
            "pre_tree_hash": self.pre_tree_hash,
            "post_tree_hash": self.post_tree_hash,
            "undo_tarball_path": self.undo_tarball_path,
            "created_at_utc": self.created_at_utc,
            "authority_effect": self.authority_effect,
        }

    def write_json(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps(self.to_dict(), indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )


def apply_file_mutation_with_snapshot(
    *,
    job_id: str,
    stage_id: str,
    paper_root: Path | str,
    store_dir: Path | str,
    relative_path: str,
    new_content: str | bytes,
) -> SnapshotRecord:
    import uuid

    root = Path(paper_root).resolve()
    if not root.is_dir():
        raise SnapshotError(f"not a directory: {root}")
    target = _canonical_mutation_target(root, relative_path)

    store = Path(store_dir)
    store.mkdir(parents=True, exist_ok=True)
    pre = tree_sha256(root)
    snap_id = str(uuid.uuid4())
    tar_path = store / f"{job_id}_{snap_id}_undo.tar.gz"
    write_undo_tarball(root, tar_path)

    target.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(new_content, str):
        target.write_text(new_content, encoding="utf-8")
    else:
        target.write_bytes(new_content)

    post = tree_sha256(root)
    return SnapshotRecord(
        snapshot_id=snap_id,
        job_id=job_id,
        stage_id=stage_id,
        pre_tree_hash=pre,
        post_tree_hash=post,
        undo_tarball_path=str(tar_path.resolve()),
        created_at_utc=datetime.now(timezone.utc).isoformat(),
    )

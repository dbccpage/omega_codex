"""Git inspection, path decoding, and worktree status helpers for inventory."""

from __future__ import annotations

import hashlib
from pathlib import Path, PurePosixPath
import subprocess

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    BASE_IGNORED_PATHS,
    BASE_TRACKED_PATHS,
    CANONICAL_LF_HASH_MODE,
    EXACT_RAW_HASH_MODE,
    EXCLUDED_PROVIDER_RUNTIME_ROOTS,
    TEXT_SUFFIXES,
)


def _git(root: Path, *args: str, ok_returncodes: tuple[int, ...] = (0,)) -> bytes:
    proc = subprocess.run(
        ["git", *args],
        cwd=root,
        capture_output=True,
        check=False,
    )
    if proc.returncode not in ok_returncodes:
        stderr = proc.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(
            f"git {' '.join(args)} failed with exit {proc.returncode}: {stderr}"
        )
    return proc.stdout


def _decode_git_paths(raw: bytes) -> list[str]:
    if not raw:
        return []
    return [
        entry.decode("utf-8", errors="surrogateescape")
        for entry in raw.rstrip(b"\0").split(b"\0")
        if entry
    ]


def _stable_id(prefix: str, value: str) -> str:
    digest = hashlib.sha256(value.encode("utf-8")).hexdigest()[:12]
    return f"{prefix}-{digest}"


def _canonical_text_bytes(data: bytes | None) -> bytes:
    if data is None:
        return b""
    text = data.decode("utf-8", errors="replace")
    normalized = "\n".join(text.splitlines())
    if normalized and not normalized.endswith("\n"):
        normalized += "\n"
    return normalized.encode("utf-8")


def _line_count(data: bytes | None) -> int:
    if not data:
        return 0
    return len(_canonical_text_bytes(data).splitlines())


def _is_text_path(path: str) -> bool:
    return PurePosixPath(path).suffix.lower() in TEXT_SUFFIXES or PurePosixPath(path).name in {
        "CLAUDE.md",
        "AGENTS.md",
    }


def _content_hash_mode(path: str, disposition: str) -> str:
    if disposition in {"Merge", "Retain"} and _is_text_path(path):
        return CANONICAL_LF_HASH_MODE
    return EXACT_RAW_HASH_MODE


def _hash_material(data: bytes, mode: str) -> bytes:
    if mode == CANONICAL_LF_HASH_MODE:
        return _canonical_text_bytes(data)
    return data


def _is_excluded(path: str, out_relative: str | None = None) -> bool:
    posix = PurePosixPath(path)
    if any(part in {".git", ".lake", "target", "node_modules"} for part in posix.parts):
        return True
    if out_relative:
        out_posix = PurePosixPath(out_relative)
        if posix == out_posix or out_posix in posix.parents:
            return True
    return False


def _relative_if_inside(root: Path, target: Path) -> str | None:
    try:
        rel = target.resolve().relative_to(root.resolve())
        return rel.as_posix()
    except ValueError:
        return None


def _worktree_dirty(root: Path) -> bool:
    tracked_changes = _git(root, "status", "--porcelain", "--untracked-files=no")
    return bool(tracked_changes.strip())


def _resolve_source_head(root: Path, requested_head: str | None) -> tuple[str, bool]:
    actual_head = _git(root, "rev-parse", "HEAD").decode("utf-8").strip()
    if requested_head is None:
        return actual_head, False

    requested_head = requested_head.strip().lower()
    if requested_head == actual_head:
        return actual_head, False

    out = _git(
        root,
        "merge-base",
        "--is-ancestor",
        requested_head,
        "HEAD",
        ok_returncodes=(0, 1),
    )
    if out == b"" and _git(root, "rev-parse", "--verify", f"{requested_head}^{{commit}}"):
        is_ancestor = subprocess.run(
            ["git", "merge-base", "--is-ancestor", requested_head, "HEAD"],
            cwd=root,
            capture_output=True,
            check=False,
        ).returncode == 0
        if not is_ancestor:
            raise ValueError(
                f"--source-head {requested_head} is not an ancestor of observed HEAD {actual_head}"
            )
        return requested_head, True

    raise ValueError(
        f"--source-head {requested_head} is not an ancestor of observed HEAD {actual_head}"
    )


def _discover_base_paths(
    root: Path, out_relative: str | None = None
) -> dict[str, dict[str, bool]]:
    paths: dict[str, dict[str, bool]] = {}

    tracked = _decode_git_paths(
        _git(root, "ls-files", "-z", "--", *BASE_TRACKED_PATHS)
    )
    for path in tracked:
        if not _is_excluded(path, out_relative):
            paths[path] = {"tracked": True, "ignored": False}

    ignored = _decode_git_paths(
        _git(
            root,
            "ls-files",
            "-z",
            "--others",
            "--ignored",
            "--exclude-standard",
            "--",
            *BASE_IGNORED_PATHS,
        )
    )
    for path in ignored:
        if not _is_excluded(path, out_relative) and not any(
            path == excluded or path.startswith(f"{excluded}/")
            for excluded in EXCLUDED_PROVIDER_RUNTIME_ROOTS
        ):
            record = paths.setdefault(path, {"tracked": False, "ignored": True})
            record["ignored"] = True

    return dict(sorted(paths.items()))


def _tracked_paths(root: Path) -> list[str]:
    return _decode_git_paths(_git(root, "ls-files", "--cached", "-z"))

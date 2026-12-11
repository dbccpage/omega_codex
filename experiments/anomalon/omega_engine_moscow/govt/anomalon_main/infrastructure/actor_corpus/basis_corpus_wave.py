"""JSONL file reader and paths for cognitive-basis waves.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from collections.abc import Iterator
from pathlib import Path
from typing import Any, TextIO

from omega_engine_cognitive_operations.infrastructure.corpus_paths import DOCS as DOCS_RELATIVE
from omega_engine_governance.domain.actor_corpus.basis_corpus_wave import (
    WAVE_FILES,
    WaveRecordError,
)


def repo_root() -> Path:
    return Path(__file__).resolve().parents[3]


def docs_dir(root: Path | None = None) -> Path:
    return (root or repo_root()) / DOCS_RELATIVE


def iter_jsonl_objects(path: Path) -> Iterator[dict[str, Any]]:
    """Decode each non-empty line with the language JSON decoder."""
    with path.open(encoding="utf-8") as handle:
        yield from iter_jsonl_objects_from_handle(handle, source=str(path))


def iter_jsonl_objects_from_handle(handle: TextIO, *, source: str) -> Iterator[dict[str, Any]]:
    for line_no, raw in enumerate(handle, start=1):
        line = raw.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            raise WaveRecordError(f"{source}:{line_no}: not JSON: {exc.msg}") from exc
        if not isinstance(obj, dict):
            raise WaveRecordError(f"{source}:{line_no}: line is not a JSON object")
        yield obj


def wave_paths(root: Path | None = None) -> list[Path]:
    base = docs_dir(root)
    return [base / name for name in WAVE_FILES]


def uid_exists(path: Path, uid: str) -> bool:
    for obj in iter_jsonl_objects(path):
        if obj.get("uid") == uid:
            return True
    return False

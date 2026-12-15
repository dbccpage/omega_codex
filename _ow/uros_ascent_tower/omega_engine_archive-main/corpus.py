"""Deterministic corpus intake for a paper or research program."""

from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Iterable

from omega_symbol_game.research_packets import (
    CorpusFileRef,
    FrozenCorpus,
    digest_payload,
)


DEFAULT_SUFFIXES = (".md", ".yaml", ".yml", ".json")
DEFAULT_EXCLUDED_DIRECTORIES = (
    ".archive",
    ".git",
    ".pytest_cache",
    "__pycache__",
    "final_evidence",
    "target",
)


def freeze_corpus(
    source: str | Path,
    include_suffixes: Iterable[str] = DEFAULT_SUFFIXES,
    excluded_directories: Iterable[str] = DEFAULT_EXCLUDED_DIRECTORIES,
) -> FrozenCorpus:
    path = Path(source).resolve()
    suffixes = {suffix.lower() for suffix in include_suffixes}
    excluded = set(excluded_directories)
    if not path.exists():
        raise FileNotFoundError(path)

    if path.is_file():
        root = path.parent
        candidates = [path]
    elif path.is_dir():
        root = path
        candidates = sorted(
            candidate
            for candidate in path.rglob("*")
            if candidate.is_file()
            and candidate.suffix.lower() in suffixes
            and not any(
                part in excluded for part in candidate.relative_to(root).parts[:-1]
            )
        )
    else:
        raise ValueError(f"unsupported corpus source: {path}")

    refs: list[CorpusFileRef] = []
    for candidate in candidates:
        resolved = candidate.resolve()
        try:
            relative = resolved.relative_to(root).as_posix()
        except ValueError as error:
            raise ValueError(f"corpus file escaped source root: {candidate}") from error
        data = resolved.read_bytes()
        refs.append(
            CorpusFileRef(
                path=relative,
                sha256=hashlib.sha256(data).hexdigest(),
                byte_count=len(data),
            )
        )
    refs.sort(key=lambda item: item.path)
    hash_payload = {
        "schema_version": "omega.frozen_research_corpus.v1",
        "files": [item.canonical_payload() for item in refs],
    }
    return FrozenCorpus(
        source_root=str(root),
        files=tuple(refs),
        corpus_sha256=digest_payload(hash_payload),
    )


def assert_corpus_unchanged(corpus: FrozenCorpus) -> None:
    root = Path(corpus.source_root)
    for item in corpus.files:
        path = (root / item.path).resolve()
        try:
            path.relative_to(root.resolve())
        except ValueError as error:
            raise RuntimeError(
                f"corpus replay path escaped root: {item.path}"
            ) from error
        if not path.is_file():
            raise RuntimeError(f"frozen corpus file is missing: {item.path}")
        data = path.read_bytes()
        if (
            len(data) != item.byte_count
            or hashlib.sha256(data).hexdigest() != item.sha256
        ):
            raise RuntimeError(f"frozen corpus file changed: {item.path}")


__all__ = [
    "DEFAULT_EXCLUDED_DIRECTORIES",
    "DEFAULT_SUFFIXES",
    "assert_corpus_unchanged",
    "freeze_corpus",
]

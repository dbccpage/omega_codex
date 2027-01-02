"""Replay custody and review obligations without pretending to prove mathematics."""

from __future__ import annotations

import hashlib
import json
import stat
from pathlib import Path
from typing import Any

import omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules  # noqa: F401  (registers the native paper-rules adapter)
from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.paper_review import (
    ReviewBundle,
    SourceBinding,
    validate_bundle,
)
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules.paper_review_rules import adjudicate


def _object_without_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def load_bundle(path: Path) -> ReviewBundle:
    raw = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_object_without_duplicates)
    return ReviewBundle.from_dict(raw)


def _file_digest(root: Path, binding: SourceBinding) -> str:
    path = root
    for part in Path(binding.path).parts:
        path /= part
        if path.is_symlink():
            raise ValueError(f"symlink evidence/source refused: {binding.path}")
    if not stat.S_ISREG(path.stat().st_mode):
        raise ValueError(f"regular file required: {binding.path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _bindings(bundle: ReviewBundle) -> tuple[SourceBinding, ...]:
    return (*bundle.sources, *(artifact for item in bundle.evidence for artifact in item.artifacts))


def _custody_errors(root: Path, bindings: tuple[SourceBinding, ...]) -> list[str]:
    errors = []
    for binding in bindings:
        try:
            observed = _file_digest(root, binding)
        except (OSError, ValueError) as exc:
            errors.append(f"UNREADABLE_ARTIFACT:{binding.path}:{exc}")
            continue
        if observed != binding.sha256:
            errors.append(f"STALE_ARTIFACT:{binding.path}")
    return errors


def replay(bundle: ReviewBundle, repo_root: Path) -> dict[str, Any]:
    """Check current source/evidence bytes twice and adjudicate the declared loop.

    No supplied command or proof checker is run; semantic reviews are explicit
    attestations. Ordinary concurrent file changes invalidate the replay.
    """
    validate_bundle(bundle)
    root = repo_root.resolve(strict=True)
    bindings = _bindings(bundle)
    errors = _custody_errors(root, bindings)
    # Validate/evaluate between observations so ordinary concurrent edits do not
    # silently inherit the reviewed revision. This is not a filesystem lock.
    adjudicate(bundle, tuple(errors))
    errors.extend(_custody_errors(root, bindings))
    return adjudicate(bundle, tuple(errors))

"""Git object and protected-anchor repository observations."""

from __future__ import annotations

import os
import re
from pathlib import Path

from omega_engine_operations.domain import cicd as protocol
from omega_engine_operations.infrastructure.cicd.local_ci_repository import (
    _anchor_path_pairs,
)

from .review_contracts import ReviewRefusal
from .review_git_runtime import run_git
from .review_runtime import _canonical_existing_path, _require_commit_oid


def parse_pr_number(input_str: str) -> str:
    if re.fullmatch(r"[1-9][0-9]*", input_str):
        return input_str
    match = re.fullmatch(
        r"https://github\.com/[^/]+/[^/]+/pull/([1-9][0-9]*)(?:/)?", input_str
    )
    if match is None:
        raise ValueError(f"Could not extract an exact PR number from {input_str!r}")
    return match.group(1)


def git_rev_parse(cwd: str, *args: str) -> str | None:
    try:
        result = run_git(Path(cwd), "rev-parse", "--verify", *args, check=False)
    except ReviewRefusal:
        return None
    if result.returncode != 0:
        return None
    return result.stdout.strip() or None


def worktree_is_clean(wt_path: str) -> tuple[bool, str]:
    try:
        status = run_git(Path(wt_path), "status", "--porcelain=v1", "-z", check=False)
        if status.returncode != 0:
            return False, f"git status failed: {status.stderr[:200]}"
        if status.stdout:
            return False, f"dirty worktree: {status.stdout[:500]!r}"
        unstaged = run_git(Path(wt_path), "diff", "--exit-code", check=False)
        staged = run_git(Path(wt_path), "diff", "--cached", "--exit-code", check=False)
    except ReviewRefusal as error:
        return False, str(error)
    if unstaged.returncode != 0:
        return False, "unstaged diff non-empty"
    if staged.returncode != 0:
        return False, "staged diff non-empty"
    return True, "clean"


def _validated_baseline(
    baseline: tuple[protocol.TrustedEvaluatorAnchorV1, ...],
) -> tuple[protocol.TrustedEvaluatorAnchorV1, ...]:
    expected = _anchor_path_pairs()
    if (
        type(baseline) is not tuple
        or len(baseline) != len(expected)
        or any(type(anchor) is not protocol.TrustedEvaluatorAnchorV1 for anchor in baseline)
    ):
        raise ReviewRefusal(
            "INVALID_TRUSTED_BASELINE",
            "trusted evaluator baseline must contain the canonical typed roster",
        )
    try:
        validated = tuple(
            protocol.TrustedEvaluatorAnchorV1.model_validate(dict(anchor), strict=True)
            for anchor in baseline
        )
    except ValueError as error:
        raise ReviewRefusal(
            "INVALID_TRUSTED_BASELINE", "trusted evaluator anchor fields are invalid"
        ) from error
    if tuple((anchor.name, anchor.path) for anchor in validated) != expected:
        raise ReviewRefusal(
            "INVALID_TRUSTED_BASELINE",
            "trusted evaluator identities must match the canonical ordered roster",
        )
    return validated


def validate_protected_anchors_before_materialization(
    repository: str | os.PathLike[str],
    *,
    candidate_head: str,
    trusted_baseline: tuple[protocol.TrustedEvaluatorAnchorV1, ...],
) -> None:
    root = _canonical_existing_path(repository, label="review repository")
    head_oid = _require_commit_oid(candidate_head, field="headRefOid")
    trusted_baseline = _validated_baseline(trusted_baseline)
    exists = run_git(root, "cat-file", "-e", f"{head_oid}^{{commit}}", check=False)
    if exists.returncode != 0:
        raise ReviewRefusal(
            "MISSING_HEAD_OBJECT", f"candidate {head_oid} is not local; reviewer never fetches"
        )
    paths = tuple(anchor.path for anchor in trusted_baseline)
    observed = run_git(root, "ls-tree", "-r", "-z", "--full-tree", head_oid, "--", *paths)
    by_path: dict[str, tuple[str, str, str]] = {}
    for record in observed.stdout.split("\0"):
        if not record:
            continue
        metadata, separator, path = record.partition("\t")
        fields = metadata.split()
        if not separator or len(fields) != 3:
            raise ReviewRefusal(
                "INVALID_PROTECTED_ANCHOR_CENSUS", "git ls-tree output was not canonical"
            )
        mode, object_type, object_oid = fields
        by_path[path] = (mode, object_type, object_oid)
    mismatches = tuple(dict.fromkeys(
        anchor.path
        for anchor in trusted_baseline
        if by_path.get(anchor.path) not in {
            ("100644", "blob", anchor.blob_oid),
            ("100755", "blob", anchor.blob_oid),
        }
    ))
    if mismatches:
        raise ReviewRefusal(
            "PROTECTED_EVALUATOR_ANCHOR_MISMATCH",
            "candidate differs from trusted evaluator bytes at: " + ", ".join(mismatches),
        )

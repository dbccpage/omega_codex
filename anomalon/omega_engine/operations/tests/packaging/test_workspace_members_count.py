"""Bind CLAUDE.md's live Rust-workspace counts to the workspace manifest."""

from __future__ import annotations

import glob
import re
import tomllib
from pathlib import Path, PurePosixPath


REPO_ROOT = Path(__file__).resolve().parents[3]
WORKSPACE_MANIFEST = REPO_ROOT / "omega_engine" / "crates_rs" / "Cargo.toml"
CLAUDE_MD = REPO_ROOT / "CLAUDE.md"

COUNT_CLAIMS = {
    "repository overview": re.compile(r"Cargo workspace with (?P<count>\d+) crates\."),
    "Rust command section": re.compile(
        r"virtual manifest with (?P<count>\d+)\s+explicit members\."
    ),
}


def _expand_workspace_paths(
    workspace_root: Path,
    patterns: list[str],
    *,
    require_crate: bool,
) -> set[Path]:
    """Expand Cargo member/exclude paths without assuming they stay explicit."""
    expanded: set[Path] = set()
    for pattern in patterns:
        assert isinstance(pattern, str) and pattern, "workspace paths must be strings"
        portable = pattern.replace("\\", "/")
        parsed = PurePosixPath(portable)
        assert not parsed.is_absolute() and ".." not in parsed.parts, (
            f"workspace path escapes the manifest directory: {pattern!r}"
        )

        matches = (
            sorted(workspace_root.glob(portable))
            if glob.has_magic(portable)
            else [workspace_root / parsed]
        )
        if require_crate:
            assert matches, f"workspace member pattern matched nothing: {pattern!r}"
            missing_manifests = [
                path for path in matches if not (path / "Cargo.toml").is_file()
            ]
            assert not missing_manifests, (
                f"workspace member paths lack Cargo.toml: {missing_manifests!r}"
            )
        expanded.update(path.resolve() for path in matches)
    return expanded


def _derived_workspace_member_count() -> int:
    assert WORKSPACE_MANIFEST.is_file(), f"missing {WORKSPACE_MANIFEST}"
    with WORKSPACE_MANIFEST.open("rb") as manifest_file:
        workspace = tomllib.load(manifest_file).get("workspace")

    assert isinstance(workspace, dict), "Cargo.toml has no [workspace] table"
    members = workspace.get("members")
    excludes = workspace.get("exclude", [])
    assert isinstance(members, list) and members, "workspace.members must be nonempty"
    assert isinstance(excludes, list), "workspace.exclude must be a list when present"

    workspace_root = WORKSPACE_MANIFEST.parent
    member_paths = _expand_workspace_paths(
        workspace_root, members, require_crate=True
    )
    excluded_paths = _expand_workspace_paths(
        workspace_root, excludes, require_crate=False
    )
    effective_members = member_paths - excluded_paths
    assert effective_members, "Cargo.toml resolves zero effective workspace members"
    return len(effective_members)


def test_claude_workspace_member_counts_match_manifest() -> None:
    """Both current-count claims must follow parsed TOML, not a test literal."""
    expected_count = _derived_workspace_member_count()
    claude_text = CLAUDE_MD.read_text(encoding="utf-8")

    for claim_name, pattern in COUNT_CLAIMS.items():
        matches = list(pattern.finditer(claude_text))
        assert len(matches) == 1, (
            f"CLAUDE.md must contain exactly one {claim_name} workspace-count claim"
        )
        documented_count = int(matches[0].group("count"))
        assert documented_count == expected_count, (
            f"CLAUDE.md {claim_name} says {documented_count}, but parsed "
            f"{WORKSPACE_MANIFEST.relative_to(REPO_ROOT)} resolves {expected_count} members"
        )

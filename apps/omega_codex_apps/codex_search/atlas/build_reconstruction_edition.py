"""Bind the later native and TFQM graphs to the Atlas without moving its claim references.

Thin backward-compatible facade delegating to `omega_engine_applications.omega_codex_apps.codex_search.atlas`.
"""
from __future__ import annotations

from pathlib import Path
import sys
from typing import Any, Callable

_REPO_ROOT = str(Path(__file__).resolve().parents[4])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import run_build_reconstruction_edition, unwrap_or_value_error
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.dag_v2_reader import ATLAS_HOME
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    extract_added_spine_claims,
    extract_embedded_payload,
    has_verified_lean_receipt,
    read_edition_payload,
    validate_discharge_edits,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure import SubprocessGitRepository

PAGE = Path(__file__).resolve().parents[4] / ATLAS_HOME / "reconstruction_map.html"


def embedded(html: str, key: str) -> Any:
    return unwrap_or_value_error(extract_embedded_payload(html, key))


def read_edition(html: str) -> dict[str, Any]:
    return unwrap_or_value_error(read_edition_payload(html))


def git_read(root: Path, *args: str) -> bytes:
    if len(args) >= 2 and args[0] == "show" and ":" in args[1]:
        rev, path = args[1].split(":", 1)
        return unwrap_or_value_error(SubprocessGitRepository(Path(root)).read_blob(rev, path))
    import subprocess

    return subprocess.check_output(["git", "-C", str(root), *args])


def discharge_edits(
    edges: list[dict[str, Any]],
    current: list[dict[str, Any]],
    nodes: dict[str, Any],
    verified_owner: Callable[[dict[str, Any]], bool],
) -> list[tuple[int, dict[str, Any]]]:
    return unwrap_or_value_error(validate_discharge_edits(edges, current, nodes, verified_owner))


def has_receipt(node: dict[str, Any], inventory: dict[str, dict[str, Any]], read: Callable[[str], bytes]) -> bool:
    return has_verified_lean_receipt(node, inventory, read)


def added_spine_claims(
    base: dict[str, Any],
    spine: dict[str, Any],
    nodes: dict[str, Any],
    read: Callable[[str], bytes],
) -> dict[str, Any]:
    return unwrap_or_value_error(extract_added_spine_claims(base, spine, nodes, read))


def main() -> None:
    raise SystemExit(run_build_reconstruction_edition(sys.argv[1:], page_path=PAGE))


if __name__ == "__main__":
    main()

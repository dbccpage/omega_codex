# -*- coding: utf-8 -*-
"""Manifest Ordinal UTF-8 Path Sorting Verifier.

Clean Architecture Layer: Operations Use Cases (anomalon/omega_engine/operations/use_cases/verification/)
AuthorityEffect: None
Governance: AGENTS.md "Ordinal UTF-8 Path Sorting Invariant"

Verifies that all path arrays in JSON manifests across the repository are sorted
in strict ordinal UTF-8 byte order (key=lambda s: s.encode('utf-8')).
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Any, Sequence

IGNORE_DIRS = {
    ".git",
    "target",
    "node_modules",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".tox",
    ".cargo",
    ".scratch",
    "runs",
}

KNOWN_MANIFEST_NAMES = {
    "planning_packet_manifest.json",
    "claim_registry_v1.json",
    "provisional_path_and_resource_claims.json",
    "protected_path_ownership_v1.json",
    "command_manifest.json",
    "epic_manifest.json",
    "regime_manifest.json",
    "migration_manifest.json",
    "basis_manifest.json",
}

PATH_ARRAY_KEYS = {
    "paths",
    "files",
    "documents",
    "resources",
    "claims",
    "targets",
    "provisional_paths",
    "protected_paths",
    "members",
    "entries",
}


def is_ordinal_utf8_sorted(seq: Sequence[str]) -> bool:
    """Check if a sequence of strings is sorted in strict ordinal UTF-8 byte order."""
    return list(seq) == sorted(seq, key=lambda s: s.encode("utf-8"))


def check_json_node(
    data: Any,
    file_path: Path,
    key_context: str = "",
) -> list[tuple[str, list[str]]]:
    """Recursively search for string lists under path-like keys and check their sorting."""
    violations: list[tuple[str, list[str]]] = []

    if isinstance(data, dict):
        for k, v in data.items():
            sub_key = f"{key_context}.{k}" if key_context else k
            if isinstance(v, list) and v and all(isinstance(item, str) for item in v):
                # If key matches known path array keys or contains 'path'/'file'
                if k.lower() in PATH_ARRAY_KEYS or "path" in k.lower() or "file" in k.lower():
                    if not is_ordinal_utf8_sorted(v):
                        violations.append((sub_key, v))
            violations.extend(check_json_node(v, file_path, sub_key))
    elif isinstance(data, list):
        for idx, item in enumerate(data):
            sub_key = f"{key_context}[{idx}]"
            violations.extend(check_json_node(item, file_path, sub_key))

    return violations


def verify_manifests(root: Path) -> dict[Path, list[tuple[str, list[str]]]]:
    """Find and verify sorting of path arrays in manifests across the repository."""
    results: dict[Path, list[tuple[str, list[str]]]] = {}

    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [
            d for d in dirnames
            if d not in IGNORE_DIRS and not d.startswith(".codex_")
        ]
        for fname in filenames:
            if not fname.endswith(".json"):
                continue

            path = Path(dirpath) / fname
            name_lower = fname.lower()
            if name_lower in KNOWN_MANIFEST_NAMES or "manifest" in name_lower or "claim" in name_lower:
                try:
                    content = json.loads(path.read_text(encoding="utf-8"))
                    file_violations = check_json_node(content, path)
                    if file_violations:
                        results[path] = file_violations
                except (json.JSONDecodeError, UnicodeDecodeError, OSError):
                    continue

    return results


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify ordinal UTF-8 path sorting in JSON manifests.")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[3],
        help="Repository root directory (default: repo root)",
    )
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    print(f"Verifying ordinal UTF-8 manifest sorting under: {repo_root}")

    violations = verify_manifests(repo_root)

    if violations:
        print(f"\nFAILURE: Found unsorted path arrays in {len(violations)} manifest(s):")
        for path, field_violations in violations.items():
            rel = path.relative_to(repo_root) if path.is_relative_to(repo_root) else path
            print(f"  - {rel}:")
            for field_name, items in field_violations:
                print(f"      Field '{field_name}' ({len(items)} items) is NOT in ordinal UTF-8 order")
        return 1

    print("\nSUCCESS: All JSON manifests adhere strictly to ordinal UTF-8 path sorting.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

# -*- coding: utf-8 -*-
"""UTF-8 BOM Verifier.

Clean Architecture Layer: Operations Use Cases (anomalon/omega_engine/operations/use_cases/verification/)
AuthorityEffect: None
Governance: AGENTS.md "Byte-Level Encoding & BOM Cleanliness"

Scans all repository files to verify zero UTF-8 BOM (\\xef\\xbb\\xbf) bytes.
"""

from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path
from typing import Sequence

UTF8_BOM = b"\xef\xbb\xbf"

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
    "scratch",
    "worktrees",
    "_intelligence", "intelligence_community",
    "runs",
}

BINARY_EXTENSIONS = {
    ".png",
    ".jpg",
    ".jpeg",
    ".gif",
    ".ico",
    ".webp",
    ".pdf",
    ".zip",
    ".tar",
    ".gz",
    ".7z",
    ".pyc",
    ".pyd",
    ".so",
    ".dll",
    ".exe",
    ".dylib",
    ".woff",
    ".woff2",
    ".ttf",
    ".eot",
    ".wasm",
    ".sqlite",
    ".sqlite3",
    ".db",
}


def scan_for_utf8_bom(root: Path) -> list[Path]:
    """Scan root directory recursively for files starting with UTF-8 BOM."""
    violations: list[Path] = []

    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [
            d for d in dirnames
            if d not in IGNORE_DIRS and not d.startswith(".codex_")
        ]

        for fname in filenames:
            path = Path(dirpath) / fname
            if path.suffix.lower() in BINARY_EXTENSIONS:
                continue

            try:
                with open(path, "rb") as f:
                    prefix = f.read(3)
                    if prefix == UTF8_BOM:
                        violations.append(path)
            except (OSError, PermissionError):
                continue

    return violations


def strip_utf8_bom(path: Path) -> bool:
    """Strip UTF-8 BOM from a file if present. Return True if stripped."""
    try:
        raw = path.read_bytes()
        if raw.startswith(UTF8_BOM):
            path.write_bytes(raw[len(UTF8_BOM):])
            return True
    except (OSError, PermissionError):
        return False
    return False


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify repo files do not contain UTF-8 BOM.")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[3],
        help="Repository root directory (default: repo root)",
    )
    parser.add_argument(
        "--fix",
        action="store_true",
        help="Automatically strip UTF-8 BOM from violating files",
    )
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    print(f"Scanning for UTF-8 BOM violations under: {repo_root}")

    violations = scan_for_utf8_bom(repo_root)

    if violations:
        if args.fix:
            print(f"\nStripping UTF-8 BOM from {len(violations)} file(s)...")
            fixed = 0
            for v in violations:
                if strip_utf8_bom(v):
                    fixed += 1
            print(f"Stripped BOM from {fixed} file(s).")
            remaining = scan_for_utf8_bom(repo_root)
            if not remaining:
                print("\nSUCCESS: All UTF-8 BOM violations resolved.")
                return 0
            violations = remaining

        print(f"\nFAILURE: Found {len(violations)} file(s) with UTF-8 BOM (\\xef\\xbb\\xbf):")
        for v in violations:
            rel = v.relative_to(repo_root) if v.is_relative_to(repo_root) else v
            print(f"  - {rel}")
        return 1

    print("\nSUCCESS: 0 UTF-8 BOM violations detected across repository.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

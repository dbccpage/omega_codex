#!/usr/bin/env python3
"""Keep F005 public descriptions and Zenodo metadata text identical."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
PACKAGES = REPO_ROOT / "omega_engine_atlas"


def description_text(package: Path) -> str:
    source = package / "docs/descriptions.md"
    text = source.read_text(encoding="utf-8-sig").strip()
    heading, separator, body = text.partition("\n\n")
    if not separator or not heading.startswith("# ") or len(body.split()) < 150:
        raise ValueError(f"{source}: expected a title and substantial public prose")
    if any(mark in body for mark in ("$", "`", "\\(", "\\[", "\\begin", "<p>")):
        raise ValueError(f"{source}: use literal Unicode prose, not TeX, code, or HTML")
    return body.strip()


def sync(name: str, *, check: bool) -> None:
    package = PACKAGES / name
    if not package.is_dir() or package.parent != PACKAGES:
        raise ValueError(f"unknown package: {name}")
    description = description_text(package)
    path = package / "zenodo_metadata.json"
    metadata = json.loads(path.read_text(encoding="utf-8-sig"))
    if check:
        if metadata.get("description") != description:
            raise ValueError(f"{name}: Zenodo description differs from docs/descriptions.md")
        print(f"{name}: description matches Zenodo metadata ({len(description.split())} words)")
        return
    metadata["description"] = description
    path.write_text(
        json.dumps(metadata, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    print(f"{name}: synchronized {len(description.split())} Unicode words")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("papers", nargs="+")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name in args.papers:
        sync(name, check=args.check)


if __name__ == "__main__":
    main()

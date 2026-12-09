# -*- coding: utf-8 -*-
"""Skill Frontmatter PyYAML Validator.

Clean Architecture Layer: Operations Use Cases (anomalon/omega_engine/operations/use_cases/packaging/)
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path
from typing import Sequence

import yaml


def validate_skill_frontmatter(filepath: Path) -> list[str]:
    """Validate YAML frontmatter boundaries and required fields in a SKILL.md file."""
    errors: list[str] = []
    try:
        lines = filepath.read_text(encoding="utf-8", errors="ignore").splitlines(keepends=True)
    except OSError as e:
        return [f"{filepath}: unable to read file - {e}"]

    if not lines or lines[0].strip() != "---":
        return [f"{filepath}: missing opening '---' frontmatter boundary"]

    closing_idx = -1
    for idx in range(1, len(lines)):
        if lines[idx].strip() == "---":
            closing_idx = idx
            break

    if closing_idx == -1:
        return [f"{filepath}: missing closing '---' frontmatter boundary"]

    fm_text = "".join(lines[1:closing_idx])
    try:
        fm = yaml.safe_load(fm_text)
        if not isinstance(fm, dict):
            errors.append(f"{filepath}: frontmatter is not a YAML dictionary")
        elif "name" not in fm or "description" not in fm:
            errors.append(f"{filepath}: missing 'name' or 'description' key in frontmatter")
    except Exception as e:
        errors.append(f"{filepath}: YAML parse error - {e}")

    return errors


def scan_skill_frontmatters(skills_dir: Path) -> list[str]:
    """Recursively scan a directory for SKILL.md files and validate their frontmatters."""
    errors: list[str] = []
    if not skills_dir.is_dir():
        return [f"{skills_dir}: directory does not exist"]

    for root, _dirs, files in os.walk(skills_dir):
        for f in files:
            if f == "SKILL.md":
                filepath = Path(root) / f
                errors.extend(validate_skill_frontmatter(filepath))

    return errors


def main(argv: Sequence[str] | None = None) -> int:
    default_dir = Path(__file__).resolve().parents[5] / "anomalon/omega_engine/operads" / "skills"
    parser = argparse.ArgumentParser(description="Validate SKILL.md YAML frontmatters.")
    parser.add_argument(
        "--skills-dir",
        type=Path,
        default=default_dir,
        help="Path to skills directory (default: repo anomalon/omega_engine/operads/skills)",
    )
    args = parser.parse_args(argv)

    skills_dir = args.skills_dir.resolve()
    errors = scan_skill_frontmatters(skills_dir)

    if errors:
        print(f"FAILED: {len(errors)} skill frontmatter errors found under {skills_dir}:")
        for err in errors:
            print(f"  - {err}")
        return 1

    print(f"ALL skill frontmatters PASSED PyYAML validation under {skills_dir}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

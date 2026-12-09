"""Shared containment finding records."""

from __future__ import annotations

from collections import defaultdict
from typing import Iterable


def _containment_finding(code: str, path: str, message: str) -> dict[str, str]:
    return {"code": code, "path": path, "message": message}


def _casefold_spelling_findings(
    observed_paths: Iterable[str],
    intended_paths: Iterable[str],
    *,
    collision_code: str,
    mismatch_code: str,
    surface_label: str,
) -> list[dict[str, str]]:
    """Reject ambiguous or unintended physical spellings of logical paths."""
    observed_by_key: dict[str, set[str]] = defaultdict(set)
    intended_by_key: dict[str, set[str]] = defaultdict(set)
    for path in observed_paths:
        observed_by_key[path.casefold()].add(path)
    for path in intended_paths:
        intended_by_key[path.casefold()].add(path)

    findings: list[dict[str, str]] = []
    for key in sorted(observed_by_key):
        spellings = sorted(observed_by_key[key])
        intended_spellings = intended_by_key.get(key, set())
        if len(spellings) > 1:
            findings.append(
                _containment_finding(
                    collision_code,
                    spellings[0],
                    f"{surface_label} exposes multiple physical spellings for one "
                    f"case-folded path: {', '.join(spellings)}.",
                )
            )
        elif intended_spellings and spellings[0] not in intended_spellings:
            intended = ", ".join(sorted(intended_spellings))
            findings.append(
                _containment_finding(
                    mismatch_code,
                    spellings[0],
                    f"{surface_label} spelling differs from the intended path: {intended}.",
                )
            )
    return findings

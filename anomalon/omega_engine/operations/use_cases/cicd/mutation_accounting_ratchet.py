"""Count declared Rust mutation markers without treating them as measured evidence."""
from __future__ import annotations

import subprocess
from collections.abc import Iterable, Mapping
from pathlib import Path

TAUTOLOGY = 'let invalid: Result<u64, &\'static str> = Err("invalid boundary mutant");'
ACCOUNTING = "// Mutation Accounting:"
PIN_REL = "anomalon/omega_engine/operations/use_cases/cicd/mutation_accounting_ratchet.json"


class RatchetRefused(ValueError):
    def __init__(self, code: str, marker: str, found: int, pinned: int, paths: tuple[str, ...]):
        super().__init__(f"{code}: {marker} found={found}, pinned={pinned}")
        self.code, self.marker, self.found, self.pinned, self.paths = code, marker, found, pinned, paths


def tracked_rust_files(root: Path) -> list[str]:
    result = subprocess.run(
        ["git", "ls-files", "-z", "--", "*.rs"], cwd=root,
        check=True, stdout=subprocess.PIPE,
    )
    return [entry for entry in result.stdout.decode("utf-8").split("\0") if entry]


def count_markers(root: Path, files: Iterable[str]) -> dict[str, dict[str, int]]:
    counts: dict[str, dict[str, int]] = {"tautology": {}, "accounting": {}}
    resolved_root = root.resolve()
    for name in files:
        path = (root / name).resolve()
        if not path.is_relative_to(resolved_root):
            raise ValueError(f"marker path escapes repository: {name}")
        lines = path.read_text(encoding="utf-8").splitlines()
        for marker, count in (
            ("tautology", sum(line.strip() == TAUTOLOGY for line in lines)),
            ("accounting", sum(line.strip().startswith(ACCOUNTING) for line in lines)),
        ):
            if count:
                counts[marker][name] = count
    return counts


def check(found: Mapping[str, Mapping[str, int]], pins: Mapping[str, int]) -> None:
    if set(found) != {"tautology", "accounting"} or set(pins) != set(found):
        raise ValueError("ratchet markers and pins must have the exact expected keys")
    for marker in ("tautology", "accounting"):
        if type(pins[marker]) is not int or pins[marker] < 0:
            raise ValueError(f"invalid ratchet pin: {marker}")
        actual = sum(found[marker].values())
        pinned = pins[marker]
        if actual != pinned:
            direction = "EXCEEDED" if actual > pinned else "STALE_PIN"
            raise RatchetRefused(
                f"MUTATION_{marker.upper()}_RATCHET_{direction}", marker,
                actual, pinned, tuple(sorted(found[marker])),
            )

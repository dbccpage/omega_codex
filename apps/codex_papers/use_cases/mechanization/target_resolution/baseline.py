"""Baseline comparison and ratchet persistence for target resolution."""

from __future__ import annotations

import datetime
import json
from collections.abc import Mapping, Sequence, Set
from pathlib import Path
from types import MappingProxyType

from apps.codex_papers.domain.rop import Err, Ok, Refusal, Result
from apps.codex_papers.domain.mechanization.target_resolution_models import (
    BaselineComparison,
    LeanWorkspacePort,
)
from apps.codex_papers.use_cases.mechanization.io_result import io_result


class BaselineManager:
    """Handles baseline persistence and non-regression verification."""

    def __init__(self, source: LeanWorkspacePort) -> None:
        self._source = source

    @staticmethod
    def compare_collisions(current: Mapping[str, Sequence[str]], base: Set[str]) -> list[str]:
        """Collision names present now and absent from the baseline."""
        return sorted(set(current) - set(base))

    @staticmethod
    def compare(
        current: Mapping[str, int], base: Mapping[str, int]
    ) -> tuple[list[str], list[str], list[str]]:
        """Compute (new_broken, regressed_worse, improved_better) targets."""
        new = sorted(target for target in current if target not in base)
        worse = sorted(
            target for target in current if target in base and current[target] > base[target]
        )
        better = sorted(
            target for target in base if target not in current or current.get(target, 0) < base[target]
        )
        return new, worse, better

    def evaluate_delta(
        self,
        current_targets: Mapping[str, int],
        baseline_targets: Mapping[str, int],
        current_collisions: Mapping[str, Sequence[str]],
        baseline_collisions: Set[str],
    ) -> BaselineComparison:
        """Construct a strongly-typed BaselineComparison."""
        new, worse, better = self.compare(current_targets, baseline_targets)
        new_coll = self.compare_collisions(current_collisions, baseline_collisions)
        return BaselineComparison(
            new_unbuildable=tuple(new),
            regressed=tuple(worse),
            improved=tuple(better),
            new_collisions=tuple(new_coll),
        )

    def write_baseline(
        self,
        baseline_path: Path,
        targets: Mapping[str, int],
        collisions: Mapping[str, Sequence[str]],
    ) -> Result[None, Refusal]:
        """Write a new baseline JSON file."""
        data = {
            "_comment": (
                "target -> count of declared roots resolving to no file. "
                "Ratchet: new entries and increases BLOCK. See the module "
                "docstring for the lake validation."
            ),
            "_measured": datetime.date.today().isoformat(),
            "targets": dict(sorted(targets.items())),
            "collisions": sorted(collisions),
        }
        text = json.dumps(data, indent=2) + "\n"
        written = io_result(baseline_path, lambda: self._source.write_text(baseline_path, text))
        if written.is_err:
            return written
        return Ok(None)

    def load_baseline(
        self, baseline_path: Path
    ) -> Result[tuple[Mapping[str, int], frozenset[str]], Refusal]:
        """Load target counts and collision names from baseline JSON."""
        present = io_result(baseline_path, lambda: self._source.is_file(baseline_path))
        if present.is_err:
            return present
        if not present.unwrap():
            return Ok((MappingProxyType({}), frozenset()))
        loaded = io_result(baseline_path, lambda: self._source.read_text(baseline_path))
        if loaded.is_err:
            return loaded
        return _decode_baseline(baseline_path, loaded.unwrap())


def _decode_baseline(
    baseline_path: Path, raw: str
) -> Result[tuple[Mapping[str, int], frozenset[str]], Refusal]:
    try:
        stored = json.loads(raw)
    except json.JSONDecodeError as exc:
        return Err(
            Refusal(
                code="lean.baseline.invalid",
                message=f"error: baseline is not valid JSON: {exc.msg}",
                locus=str(baseline_path),
            )
        )
    if not isinstance(stored, dict):
        return _invalid(baseline_path, "error: baseline JSON must be an object")
    targets = stored.get("targets", {})
    collisions = stored.get("collisions", [])
    if not isinstance(targets, dict) or not isinstance(collisions, list):
        return _invalid(baseline_path, "error: baseline targets and collisions have the wrong shape")
    frozen: dict[str, int] = {}
    for key, count in targets.items():
        if type(key) is not str or type(count) is not int:
            return _invalid(baseline_path, "error: baseline targets must map names to integer counts")
        frozen[key] = count
    names: list[str] = []
    for name in collisions:
        if type(name) is not str:
            return _invalid(baseline_path, "error: baseline collisions must be a list of names")
        names.append(name)
    return Ok((MappingProxyType(frozen), frozenset(names)))


def _invalid(path: Path, message: str) -> Err[Refusal]:
    return Err(Refusal(code="lean.baseline.invalid", message=message, locus=str(path)))

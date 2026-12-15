"""
Autoskill → Physics Miner.

Consumes operational observations (telemetry, majority choices,
numeric limits) and produces candidate ``Bedrock`` constants as
proposals on disk.  These proposals are NOT live — they enter the
GenesisLedger only after a Hard Fork (council review + approval).

Output layout::

    physics/proposals/
        CONSTANT_NAME.bedrock   — raw ``b"NAME=VALUE"``
        index.json              — manifest
"""
from __future__ import annotations

import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Union


@dataclass(frozen=True, slots=True)
class Observation:
    """A single telemetry observation."""

    key: str
    value: Union[int, float, str]


@dataclass(frozen=True, slots=True)
class MinedConstant:
    """A proposed Bedrock constant."""

    name: str
    raw: bytes

    @property
    def value_str(self) -> str:
        return self.raw.decode("utf-8").split("=", 1)[-1]


class PhysicsMiner:
    """Converts operational observations into Bedrock proposals.

    Aggregation rules:
        - Numeric observations → ``max`` (conservative ceiling).
        - String observations → ``majority vote`` (most frequent).

    Proposals are written as ``NAME.bedrock`` files (raw bytes)
    with a JSON index manifest.
    """

    def __init__(self, out_dir: str = "physics/proposals") -> None:
        self._out_dir: Path = Path(out_dir)

    # -- mining ---------------------------------------------------------

    def mine(
        self, observations: Iterable[Observation]
    ) -> List[MinedConstant]:
        """Aggregate observations into proposed constants."""
        buckets: Dict[str, List[Observation]] = {}
        for obs in observations:
            buckets.setdefault(obs.key, []).append(obs)

        proposals: List[MinedConstant] = []
        for key, obs_list in buckets.items():
            nums = [
                o.value for o in obs_list if isinstance(o.value, (int, float))
            ]
            strs = [
                str(o.value) for o in obs_list if isinstance(o.value, str)
            ]

            name = key.upper()
            if nums and not strs:
                # Numeric → conservative max
                raw = f"{name}={int(max(nums))}".encode("utf-8")
                proposals.append(MinedConstant(name=name, raw=raw))
            elif strs and not nums:
                # String → majority vote
                counter = Counter(strs)
                best = counter.most_common(1)[0][0]
                raw = f"{name}={best}".encode("utf-8")
                proposals.append(MinedConstant(name=name, raw=raw))
            elif nums:
                # Mixed → prefer numeric ceiling
                raw = f"{name}={int(max(nums))}".encode("utf-8")
                proposals.append(MinedConstant(name=name, raw=raw))

        return proposals

    # -- persistence ----------------------------------------------------

    def write(self, mined: List[MinedConstant]) -> Path:
        """Write proposals to disk and return the index path.

        Creates the output directory if it does not exist.
        """
        self._out_dir.mkdir(parents=True, exist_ok=True)
        index_entries: List[Dict[str, str]] = []

        for m in mined:
            filepath = self._out_dir / f"{m.name}.bedrock"
            filepath.write_bytes(m.raw)
            index_entries.append(
                {"name": m.name, "file": str(filepath), "value": m.value_str}
            )

        index_path = self._out_dir / "index.json"
        index_path.write_text(
            json.dumps(index_entries, indent=2), encoding="utf-8"
        )
        return index_path

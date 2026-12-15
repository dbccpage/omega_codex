"""Tests for PhysicsMiner — Autoskill → Physics proposals."""
from __future__ import annotations

import json
from pathlib import Path

from anomalon_kernel.domain.invariants.physics_miner import (
    MinedConstant,
    Observation,
    PhysicsMiner,
)


class TestMining:
    def test_numeric_max(self) -> None:
        obs = [
            Observation("fuel", 10),
            Observation("fuel", 20),
            Observation("fuel", 15),
        ]
        miner = PhysicsMiner()
        results = miner.mine(obs)
        assert len(results) == 1
        assert results[0].name == "FUEL"
        assert results[0].raw == b"FUEL=20"

    def test_string_majority(self) -> None:
        obs = [
            Observation("mode", "fast"),
            Observation("mode", "fast"),
            Observation("mode", "slow"),
        ]
        miner = PhysicsMiner()
        results = miner.mine(obs)
        assert len(results) == 1
        assert results[0].name == "MODE"
        assert results[0].raw == b"MODE=fast"

    def test_mixed_prefers_numeric(self) -> None:
        obs = [
            Observation("x", 42),
            Observation("x", "hello"),
        ]
        miner = PhysicsMiner()
        results = miner.mine(obs)
        assert len(results) == 1
        assert results[0].raw == b"X=42"

    def test_empty_input(self) -> None:
        miner = PhysicsMiner()
        results = miner.mine([])
        assert results == []


class TestWrite:
    def test_writes_files(self, tmp_path: Path) -> None:
        miner = PhysicsMiner(out_dir=str(tmp_path / "proposals"))
        mined = [
            MinedConstant("FUEL", b"FUEL=20"),
            MinedConstant("MODE", b"MODE=fast"),
        ]
        index_path = miner.write(mined)

        assert index_path.exists()
        assert (tmp_path / "proposals" / "FUEL.bedrock").exists()
        assert (tmp_path / "proposals" / "MODE.bedrock").exists()

        # Verify raw bytes
        assert (tmp_path / "proposals" / "FUEL.bedrock").read_bytes() == b"FUEL=20"

        # Verify index JSON
        index = json.loads(index_path.read_text())
        assert len(index) == 2
        names = {e["name"] for e in index}
        assert names == {"FUEL", "MODE"}

    def test_creates_directory(self, tmp_path: Path) -> None:
        target = tmp_path / "deep" / "nested" / "proposals"
        miner = PhysicsMiner(out_dir=str(target))
        miner.write([MinedConstant("X", b"X=1")])
        assert target.exists()

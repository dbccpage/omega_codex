"""Every pytest.ini testpath must exist, and the cicd and hooks lanes run by default."""

from __future__ import annotations

import configparser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

LANE = ["omega_engine_operations/tests/cicd", "omega_engine_operations/tests/hooks"]
COVERED = [
    "omega_engine_operations/tests/cicd/test_challenge_harness_lints.py",
    "omega_engine_operations/tests/cicd/test_green_runner.py",
]


def _testpaths() -> list[str]:
    parser = configparser.ConfigParser()
    parser.read(ROOT / "pytest.ini", encoding="utf-8")
    return [line.strip() for line in parser["pytest"]["testpaths"].splitlines() if line.strip()]


def test_every_testpath_exists() -> None:
    missing = sorted(p for p in _testpaths() if not (ROOT / p).exists())
    assert missing == []


def test_cicd_and_hooks_lanes_run_by_default() -> None:
    paths = _testpaths()
    assert [p for p in LANE if p not in paths] == []
    assert [p for p in COVERED if p in paths] == []

"""Replay existing finite-table Rust targets. No Lean/Rust equivalence claim. AuthorityEffect: None."""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
MANIFEST = ROOT / "omega_engine/crates_rs/Cargo.toml"
TARGETS = (
    "adversarial_challenge_tests", "adversarial_stress_tests",
    "bicategory_coherence_tests", "boundary_tests", "interchange_proptests",
    "mutation_kill_tests", "soviet_allocation_tests",
)


@pytest.mark.parametrize("target", TARGETS)
def test_native_integration_target(target: str) -> None:
    assert MANIFEST.with_name("Cargo.lock").is_file()
    result = subprocess.run(
        ["cargo", "test", "--locked", "--offline", "-j", "1",
         "--manifest-path", str(MANIFEST), "-p", "omega_higher_category_theory",
         "--test", target],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
        check=False, timeout=600,
    )
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    summaries = re.findall(r"test result: ok\. (\d+) passed; (\d+) failed; (\d+) ignored", output)
    assert len(summaries) == 1, output
    passed, failed, ignored = map(int, summaries[0])
    assert passed > 0 and failed == 0 and ignored == 0, output

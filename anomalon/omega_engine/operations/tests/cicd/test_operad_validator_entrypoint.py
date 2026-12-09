"""The catalog's script entrypoint and package invocation share valid imports."""

import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[5]
SCRIPT = ROOT / "anomalon/omega_engine/operads/skill_operad/validate_operad.py"


@pytest.mark.parametrize("invocation", ["script", "module"])
def test_operad_validator_resolves_package_imports(invocation, tmp_path):
    arguments = (
        ["-I", str(SCRIPT)] if invocation == "script"
        else ["-m", "anomalon.omega_engine.operads.skill_operad.validate_operad"]
    )
    result = subprocess.run(
        [sys.executable, *arguments],
        cwd=tmp_path if invocation == "script" else ROOT,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert "Structural registry validation PASS" in result.stdout
    assert "not counted as global success" in result.stdout
    assert "automatic merges disabled" in result.stdout

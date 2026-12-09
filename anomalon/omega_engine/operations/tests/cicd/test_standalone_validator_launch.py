"""Existing validator scripts must run without an injected PYTHONPATH."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_execution import _run_bounded_process


@pytest.mark.parametrize(
    ("relative", "expected"),
    [
        (
            "anomalon/omega_engine/operads/skill_operad/validate_operad.py",
            "Structural registry validation PASS",
        ),
        ("anomalon/omega_engine/operads/skill_operad/skill_compiler/rule_gate.py", "PASS: rule trees match"),
    ],
)
def test_standalone_validator_uses_source_owner_without_pythonpath(relative, expected):
    root = next(parent for parent in Path(__file__).resolve().parents if (parent / ".git").exists())
    result = _run_bounded_process([sys.executable, "-B", relative], cwd=root, timeout=60)
    assert result.returncode == 0, (result.stdout, result.stderr)
    assert expected.encode() in result.stdout
    assert b"ModuleNotFoundError" not in result.stderr

"""A-44: an autop-check run past its timeout is a typed failure, not a hang."""

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import verify_autop_examples as v  # noqa: E402


def test_timeout_becomes_a_typed_failure(tmp_path, monkeypatch):
    seen = {}

    def slow_run(cmd, **kwargs):
        seen["timeout"] = kwargs.get("timeout")
        raise subprocess.TimeoutExpired(cmd, kwargs.get("timeout"))

    monkeypatch.setattr(v.subprocess, "run", slow_run)
    with pytest.raises(RuntimeError, match="AUTOP_CHECK_TIMEOUT"):
        v.run_compiler_verification(tmp_path, tmp_path)
    assert seen["timeout"] == v.AUTOP_CHECK_TIMEOUT_SECONDS

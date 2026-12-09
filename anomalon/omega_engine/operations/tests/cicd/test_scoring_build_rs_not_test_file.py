"""build.rs and files named fixtures are production code for Gate 3."""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd.code_scoring_evaluator import score_source_file

_UNWRAP_RS = "fn main() {\n    let v = Some(1).unwrap();\n    let _ = v;\n}\n"


@pytest.mark.parametrize("name", ["build.rs", "fixtures.rs"])
def test_unwrap_in_build_rs_or_fixtures_is_not_failure_safety_a(tmp_path: Path, name: str) -> None:
    source = tmp_path / name
    source.write_text(_UNWRAP_RS, encoding="utf-8")
    record = score_source_file(source)
    assert record.failure_safety.grade == "E"
    assert "unwrap" in record.failure_safety.rationale

from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.cicd import module_shadow_scan


def test_default_baseline_path_pins_known_shadow_body(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    repo_root = tmp_path / "repo"
    crates = repo_root / "omega_engine" / "crates"
    first = crates / "alpha" / "module.py"
    second = crates / "beta" / "module.py"
    body = "\n".join(f"VALUE_{index} = {index}" for index in range(40)) + "\n"
    for path in (first, second):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body, encoding="utf-8")

    violation = module_shadow_scan.scan(repo_root)[0]
    baseline = repo_root / module_shadow_scan.BASELINE_PATH
    baseline.parent.mkdir(parents=True, exist_ok=True)
    baseline.write_text(
        json.dumps(
            {
                "schema_version": module_shadow_scan.SCHEMA_VERSION,
                "pinned": [module_shadow_scan._key(violation)],
            }
        ),
        encoding="utf-8",
    )

    assert module_shadow_scan.main(["--repo-root", str(repo_root)]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["baseline_pinned_count"] == 1
    assert report["status"] == "CLEAN"
    assert report["violations"] == []

"""System red-team baseline runner command-shape tests."""

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.verification.system_red_team import baseline


def test_cargo_job_argv_is_offline_single_package_and_optional_filter():
    cargo = Path("C:/tools/cargo.exe")
    argv = baseline.cargo_job_argv(cargo, "linear_algebra")
    assert Path(argv[0]) == cargo
    assert argv[1:] == [
        "test",
        "--offline",
        "--locked",
        "--no-fail-fast",
        "-j",
        "1",
        "-p",
        "linear_algebra",
    ]
    assert baseline.cargo_job_argv(
        cargo,
        "linear_algebra",
        "smith_normal_form::tests::snf_triangle_incidence",
    )[-1] == "smith_normal_form::tests::snf_triangle_incidence"


@pytest.mark.parametrize("timeout", [0, -1, 1801, "120"])
def test_baseline_timeout_validator_rejects_out_of_range_values(tmp_path, monkeypatch, timeout):
    monkeypatch.setattr(baseline, "git", lambda *args: b"")
    output = tmp_path.parent / f"{tmp_path.name}-out"
    with pytest.raises(ValueError, match="TIMEOUT_SECONDS"):
        baseline.run(
            tmp_path,
            output,
            "python",
            ["fixture.py"],
            timeout_seconds=timeout,
        )

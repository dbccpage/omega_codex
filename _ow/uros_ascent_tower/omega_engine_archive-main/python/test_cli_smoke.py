import subprocess
import sys
import os
import json
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CLI_ENV = {**os.environ, "PYTHONPATH": str(REPO_ROOT)}


def test_cli_demo(tmp_path):
    res = subprocess.run(
        [sys.executable, "-m", "omega_epk.cli", "demo"],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode == 0
    assert "Running canonical single-path failure:" in res.stdout
    assert "LPR: 1.000" in res.stdout
    assert "GPR: 0.000" in res.stdout


def test_cli_simulate_swe(tmp_path):
    res = subprocess.run(
        [
            sys.executable,
            "-m",
            "omega_epk.cli",
            "simulate",
            "swe",
            "--n",
            "10",
            "--beta",
            "1.0",
            "--seed",
            "7",
        ],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode == 0
    assert "LPR:" in res.stdout
    assert "GPR:" in res.stdout
    assert "RKE:" not in res.stdout


def test_cli_simulate_hwe(tmp_path):
    res = subprocess.run(
        [
            sys.executable,
            "-m",
            "omega_epk.cli",
            "simulate",
            "hwe",
            "--n",
            "10",
            "--beta",
            "1.0",
            "--seed",
            "7",
        ],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode == 0


def test_cli_simulate_tau(tmp_path):
    res = subprocess.run(
        [
            sys.executable,
            "-m",
            "omega_epk.cli",
            "simulate",
            "tau",
            "--n",
            "10",
            "--beta",
            "1.0",
            "--seed",
            "7",
        ],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode == 0


def test_cli_simulate_activation(tmp_path):
    res = subprocess.run(
        [
            sys.executable,
            "-m",
            "omega_epk.cli",
            "simulate",
            "activation",
            "--seed",
            "7",
        ],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode == 0
    assert "Active Experts (M)" in res.stdout


def test_cli_simulate_poe_moe(tmp_path):
    res = subprocess.run(
        [sys.executable, "-m", "omega_epk.cli", "simulate", "poe-moe", "--seed", "7"],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode == 0
    assert "Architecture" in res.stdout


def test_cli_rejects_invalid_n(tmp_path):
    res = subprocess.run(
        [sys.executable, "-m", "omega_epk.cli", "simulate", "swe", "--n", "0"],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode != 0
    assert "must be positive" in res.stderr


def test_cli_rejects_nan_beta(tmp_path):
    res = subprocess.run(
        [sys.executable, "-m", "omega_epk.cli", "simulate", "swe", "--beta", "nan"],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode != 0
    assert "must be finite" in res.stderr


def test_cli_analyze_writes_reports_with_beta_seed(tmp_path):
    jsonl = tmp_path / "fixture.jsonl"
    row = {
        "task_id": "case_1",
        "example_type": "swe",
        "source_state": "S_a",
        "boundary_state": "S_b",
        "target_state": "S_c",
        "first_local_pass": True,
        "second_local_pass": True,
        "global_pass": False,
        "first_cost": 1.0,
        "second_cost": 2.0,
    }
    jsonl.write_text(json.dumps(row) + "\n", encoding="utf-8")

    res = subprocess.run(
        [
            sys.executable,
            "-m",
            "omega_epk.cli",
            "analyze",
            str(jsonl),
            "--beta",
            "2.0",
            "--seed",
            "11",
        ],
        capture_output=True,
        text=True,
        cwd=tmp_path,
        env=CLI_ENV,
    )
    assert res.returncode == 0
    report = tmp_path / "reports" / f"{jsonl.stem}_report.json"
    assert report.exists()
    parsed = json.loads(report.read_text(encoding="utf-8"))
    assert parsed["beta"] == 2.0
    assert parsed["seed"] == 11

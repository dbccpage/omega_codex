"""Tests for PFP Source Gate (S7 fast-gate check). AuthorityEffect: None."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import pfp_source_gate as gate


def test_clean_tree_passes() -> None:
    repo_root = Path(__file__).resolve().parents[5]
    findings = gate.find_findings(repo_root)
    assert findings == [], f"Unexpected findings on clean tree: {findings}"


def test_modified_ported_file_detected(tmp_path: Path) -> None:
    target_file = tmp_path / "pkg" / "mod.py"
    target_file.parent.mkdir(parents=True)
    target_file.write_text("print('original')\n", encoding="utf-8")
    actual_sha = gate.sha256_lf(target_file)

    manifest = {
        "source_repository": "dbccpage/proposal_fidelity_protocol_pfp",
        "source_commit": "a" * 40,
        "files": {
            "test_group": [
                {
                    "source": "src/mod.py",
                    "target": "pkg/mod.py",
                    "source_sha256_lf": "0" * 64,
                    "ported_sha256": actual_sha,
                }
            ]
        },
    }
    manifest_path = tmp_path / gate.SOURCE_MANIFEST_REL
    manifest_path.parent.mkdir(parents=True)
    manifest_path.write_text(json.dumps(manifest), encoding="utf-8")

    assert gate.find_findings(tmp_path) == []

    # Tamper with the ported file
    target_file.write_text("print('tampered')\n", encoding="utf-8")
    findings = gate.find_findings(tmp_path)
    assert len(findings) == 1
    assert findings[0].startswith("PORTED_FILE_MODIFIED pkg/mod.py")


def test_missing_ported_file_detected(tmp_path: Path) -> None:
    manifest = {
        "source_repository": "dbccpage/proposal_fidelity_protocol_pfp",
        "source_commit": "a" * 40,
        "files": {
            "test_group": [
                {
                    "source": "src/mod.py",
                    "target": "pkg/missing.py",
                    "source_sha256_lf": "0" * 64,
                    "ported_sha256": "1" * 64,
                }
            ]
        },
    }
    manifest_path = tmp_path / gate.SOURCE_MANIFEST_REL
    manifest_path.parent.mkdir(parents=True)
    manifest_path.write_text(json.dumps(manifest), encoding="utf-8")

    findings = gate.find_findings(tmp_path)
    assert len(findings) == 1
    assert findings[0] == "PORTED_FILE_MISSING pkg/missing.py"


def test_missing_manifest_detected(tmp_path: Path) -> None:
    findings = gate.find_findings(tmp_path)
    assert len(findings) == 1
    assert findings[0].startswith("SOURCE_MANIFEST_MISSING")


@pytest.mark.parametrize(
    "payload",
    [
        "{}",
        '{"source_commit": "wrong"}',
        '{"files":{},"files":{}}',
        "null",
        "{",
    ],
)
def test_invalid_manifest_fails_report(tmp_path: Path, capsys, payload: str) -> None:
    manifest_path = tmp_path / gate.SOURCE_MANIFEST_REL
    manifest_path.parent.mkdir(parents=True)
    manifest_path.write_text(payload, encoding="utf-8")

    assert gate.main(["--repo-root", str(tmp_path), "--report"]) == 1
    assert "SOURCE_MANIFEST_CORRUPT" in capsys.readouterr().out


@pytest.mark.parametrize(
    "files",
    [
        {},
        {"group": {}},
        {"group": []},
        {"group": [None]},
        {"group": [{"source": "src", "target": "../outside"}]},
        {
            "group": [
                {
                    "source": "src",
                    "target": target,
                    "source_sha256_lf": "0" * 64,
                    "ported_sha256": "1" * 64,
                }
                for target in ("pkg/mod.py", "pkg/MOD.py")
            ],
        },
    ],
)
def test_invalid_file_entries_are_refused(tmp_path: Path, files: dict) -> None:
    manifest_path = tmp_path / gate.SOURCE_MANIFEST_REL
    manifest_path.parent.mkdir(parents=True)
    manifest_path.write_text(
        json.dumps(
            {
                "source_repository": "dbccpage/proposal_fidelity_protocol_pfp",
                "source_commit": "a" * 40,
                "files": files,
            }
        ),
        encoding="utf-8",
    )
    findings = gate.find_findings(tmp_path)
    assert len(findings) == 1
    assert findings[0].startswith("SOURCE_MANIFEST_CORRUPT")


def test_unavailable_diff_fails() -> None:
    root = Path(__file__).resolve().parents[5]
    findings = gate.find_findings(root, "refs/heads/pfp-source-test-missing-base")
    assert len(findings) == 1
    assert findings[0].startswith("SOURCE_DIFF_UNAVAILABLE")


def test_port_refuses_incomplete_export_before_writing(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[5]
    source, output = tmp_path / "source", tmp_path / "output"
    fixture = source / "pfp/infrastructure/workflow_runtime.py"
    fixture.parent.mkdir(parents=True)
    fixture.write_text("# a partial source export\n", encoding="utf-8")

    result = subprocess.run(
        [
            sys.executable,
            str(root / "anomalon/omega_engine/pfp/workflows/port_from_pfp.py"),
            str(source),
            str(output),
            "a" * 40,
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )

    assert result.returncode != 0
    assert "PFP_EXPORT_MISSING:" in result.stderr
    assert "experiments/p1_rewrite_ab/tasks_tier_s.jsonl" in result.stderr
    assert not output.exists()

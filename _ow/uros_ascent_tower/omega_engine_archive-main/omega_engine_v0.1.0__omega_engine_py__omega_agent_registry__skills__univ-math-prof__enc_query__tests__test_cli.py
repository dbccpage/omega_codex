"""Task 6: CLI smoke (select / update / ingest)."""

import json
from pathlib import Path

import pytest

from enc_query import cli
from enc_query.query import EncWriteRefused, load_crosswalk

REPO = Path(__file__).resolve().parents[5]
RUN_003 = (
    REPO / "omega_engine/research/omega_structure_sweep/04_model_runs/run_003_paper_001"
)


def test_cli_select(tmp_sweep_env, capsys):
    rc = cli.main(["select", "--paper", "001"])
    assert rc == 0
    out = capsys.readouterr().out
    assert "ENC-0218" in out
    assert "PO-001-001" in out
    assert "GAPS" in out


def test_cli_update_set(tmp_sweep_env, capsys):
    rc = cli.main(
        [
            "update",
            "--paper",
            "001",
            "--sweep-id",
            "PO-001-001",
            "--set",
            "enc_ref=ENC-0521",
        ]
    )
    assert rc == 0
    cw = load_crosswalk("001")
    link = {ln.sweep_id: ln for ln in cw.links}["PO-001-001"]
    assert link.enc_id == "ENC-0521"


def test_cli_update_set_rejects_forbidden(tmp_sweep_env):
    with pytest.raises(EncWriteRefused):
        cli.main(
            [
                "update",
                "--paper",
                "001",
                "--sweep-id",
                "PO-001-001",
                "--set",
                "status=PROVED",
            ]
        )


def test_cli_ingest(tmp_sweep_env, capsys):
    rc = cli.main(["ingest", "--run", str(RUN_003)])
    assert rc == 0
    capsys.readouterr().out
    written = tmp_sweep_env / "paper_001.sweep.json"
    assert written.is_file()
    d = json.loads(written.read_text(encoding="utf-8"))
    assert d["paper"] == "001"
    assert any(p["id"] == "SCP-001-02-015" for p in d["packets"])

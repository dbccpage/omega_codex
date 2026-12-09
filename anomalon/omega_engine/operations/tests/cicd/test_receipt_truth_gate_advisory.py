"""Manual diagnostics remain optional; advisory findings are not a clean pass."""

from anomalon.omega_engine.operations.controllers import receipt_truth_gate_cli as cli
from anomalon.omega_engine.operations.domain.cicd.gate_spec import load_gate_catalog_yaml
from anomalon.omega_engine.operations.infrastructure.cicd.filesystem_text import FilesystemTextReader


def test_legacy_automatic_route_is_retired_without_loading_a_root(monkeypatch, capsys):
    def no_default_root():
        raise AssertionError("A manual diagnostic must require an explicit path")

    monkeypatch.setattr(cli, "repo_root", no_default_root)
    assert cli.main([]) == 2
    assert "retired" in capsys.readouterr().err


def test_stale_automatic_receipt_row_is_absent_from_catalog():
    specs = load_gate_catalog_yaml(FilesystemTextReader())
    assert "receipt_truth_live_legacy_v1" not in {spec.gate_id for spec in specs}


def test_nonstrict_malformed_receipt_is_reported_as_advisory(tmp_path, monkeypatch, capsys):
    packet = tmp_path / "packet"
    packet.mkdir()
    (packet / "execution_receipt.yaml").write_text("python: missing/test.py\n", encoding="utf-8")
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(packet)]) == 0
    output = capsys.readouterr().out
    assert "MALFORMED_RECEIPT" in output
    assert "ADVISORY: 0 blocking finding(s); 1 advisory finding(s)." in output
    assert "PASS:" not in output


def test_nonstrict_contradiction_still_blocks_and_counts_advisory(tmp_path, monkeypatch, capsys):
    packet = tmp_path / "packet"
    packet.mkdir()
    (packet / "execution_receipt.yaml").write_text(
        "status: PASS\npython:\n  test: missing/test.py\n  result: FAIL\n", encoding="utf-8",
    )
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(packet)]) == 1
    output = capsys.readouterr().out
    assert "CONTRADICTION" in output and "DANGLING_TEST" in output
    assert "FAIL: 1 blocking finding(s); 1 advisory finding(s)." in output


def test_manual_honest_abstention_still_has_clean_summary(tmp_path, monkeypatch, capsys):
    packet = tmp_path / "packet"
    packet.mkdir()
    (packet / "execution_receipt.yaml").write_text(
        "status: LEAN_UNVERIFIED\nlean:\n  result: NOT_ATTEMPTED\n", encoding="utf-8",
    )
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(packet)]) == 0
    assert "PASS: 0 finding(s)." in capsys.readouterr().out

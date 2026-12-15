"""Task 4: select() + gap computation (real run_003 + paper_001.md)."""

from enc_query.query import select

RUN_003 = "omega_engine/research/omega_structure_sweep/04_model_runs/run_003_paper_001"


def test_select_001_shape(tmp_sweep_env):
    rep = select("001")
    for key in (
        "paper",
        "enc_entries",
        "packets",
        "obligations",
        "lean_targets",
        "killed",
        "gaps",
    ):
        assert key in rep, key

    assert rep["paper"] == "001"
    assert len(rep["enc_entries"]) == 7

    pkt_ids = {p["id"] for p in rep["packets"]}
    assert "SCP-001-02-015" in pkt_ids

    obl_ids = {o["id"] for o in rep["obligations"]}
    assert "PO-001-001" in obl_ids


def test_select_gaps_po_without_enc(tmp_sweep_env):
    rep = select("001")
    gaps = rep["gaps"]
    for key in ("sweep_without_enc", "enc_without_sweep", "status_mismatches"):
        assert key in gaps
    # PO-001-001 has no ENC entry -> appears as a sweep gap
    assert "PO-001-001" in gaps["sweep_without_enc"]


def test_select_enc_without_sweep(tmp_sweep_env):
    # With an empty crosswalk, all 7 ENC entries have no back-link.
    rep = select("001")
    enc_ids = {e["id"] for e in rep["enc_entries"]}
    assert set(rep["gaps"]["enc_without_sweep"]) == enc_ids


def test_select_normalizes_on_the_fly_without_sweep_json(tmp_sweep_env):
    # tmp_sweep_env points the sweep dir at an empty temp dir, so there is no
    # paper_001.sweep.json; select must normalize run_003 directly.
    rep = select("001")
    assert len(rep["packets"]) >= 4

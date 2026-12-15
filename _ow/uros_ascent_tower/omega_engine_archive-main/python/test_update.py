"""Task 5: update() writes sweep layer only; refuses ENC writes."""

import hashlib
from pathlib import Path

import pytest

from enc_query.query import select, update, EncWriteRefused, load_crosswalk
from enc_query.enc_read import paper_view_path

REPO = Path(__file__).resolve().parents[5]


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_crosswalk_roundtrip_and_stale_flag(tmp_sweep_env):
    enc_view = paper_view_path("001")
    before = _sha(enc_view)

    update("001", sweep_id="PO-001-001", enc_ref="ENC-9999")
    rep = select("001")

    # link reflected: PO-001-001 now has an enc_ref, leaves sweep_without_enc
    obls = {o["id"]: o for o in rep["obligations"]}
    assert obls["PO-001-001"]["enc_ref"] == "ENC-9999"
    assert "PO-001-001" not in rep["gaps"]["sweep_without_enc"]
    # ENC-9999 absent from the view -> flagged stale
    assert "ENC-9999" in rep["gaps"]["stale_links"]

    # ENC paper view byte-unchanged
    assert _sha(enc_view) == before


def test_crosswalk_persisted(tmp_sweep_env):
    update(
        "001", sweep_id="AX-001-001", enc_ref="ENC-0218", claim_id="RE1", note="seed"
    )
    cw = load_crosswalk("001")
    link = {elem.sweep_id: elem for elem in cw.links}["AX-001-001"]
    assert link.enc_id == "ENC-0218"
    assert link.claim_id == "RE1"
    assert link.note == "seed"


def test_lean_status_persisted(tmp_sweep_env):
    update("001", lean_target="PO-001-020", lean_status="compiled")
    rep = select("001")
    lts = {lt["id"]: lt for lt in rep["lean_targets"]}
    assert lts["PO-001-020"]["lean_status"] == "compiled"


def test_guardrail_refuses_status_write(tmp_sweep_env):
    with pytest.raises(EncWriteRefused):
        update("001", sweep_id="PO-001-001", field="status", value="PROVED-PROSE")


def test_guardrail_refuses_arbitrary_enc_field(tmp_sweep_env):
    for bad in ("aliases", "name", "kind", "frontmatter"):
        with pytest.raises(EncWriteRefused):
            update("001", sweep_id="PO-001-001", field=bad, value="x")


def test_bad_lean_status_rejected(tmp_sweep_env):
    with pytest.raises(ValueError):
        update("001", lean_target="PO-001-020", lean_status="nonsense")


def test_update_never_writes_entries_dir(tmp_sweep_env):
    # The whole entries/ tree must be untouched. Snapshot mtimes of the dir.
    entries = REPO / "omega_engine/research/encyclopedia/entries"
    if entries.is_dir():
        before = {p: p.stat().st_mtime_ns for p in entries.rglob("*") if p.is_file()}
        update("001", sweep_id="PO-001-001", enc_ref="ENC-0521")
        after = {p: p.stat().st_mtime_ns for p in entries.rglob("*") if p.is_file()}
        assert before == after
    else:
        # still must succeed and write only into the temp sweep dir
        update("001", sweep_id="PO-001-001", enc_ref="ENC-0521")
        wrote = list(tmp_sweep_env.glob("*.json"))
        assert wrote

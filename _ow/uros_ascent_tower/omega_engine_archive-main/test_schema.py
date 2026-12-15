"""Task 1: sweep.json + crosswalk schema round-trip and validation."""

import pytest

from enc_query.schema import (
    ObjectRec,
    AxiomRec,
    PacketRec,
    ObligationRec,
    LeanTargetRec,
    KilledRec,
    SweepIndex,
    CrosswalkLink,
    Crosswalk,
)


def _one_of_each() -> dict:
    return {
        "paper": "001",
        "run_id": "run_003_paper_001",
        "bundle_sha256": "abc123",
        "schema_version": 1,
        "generated_by": "python-normalizer",
        "objects": [
            {
                "id": "OBJ-001-001",
                "name": "finite poset P",
                "kind": "DEFINED",
                "enc_ref": None,
            }
        ],
        "axioms": [
            {
                "id": "AX-001-001",
                "statement": "contractive",
                "layer": "CODA-FOC",
                "enc_ref": None,
            }
        ],
        "packets": [
            {
                "id": "SCP-001-02-015",
                "status": "survived",
                "strength": "EMBED",
                "essence": "two-term cochain complex",
                "enc_ref": None,
            }
        ],
        "obligations": [
            {
                "id": "PO-001-001",
                "type": "norm_bound",
                "informal": "||Delta||_op <= 2|E_cov|",
                "lean_target": "PO-001-001",
                "enc_ref": None,
            }
        ],
        "lean_targets": [
            {
                "id": "PO-001-001",
                "lean_status": "theorem_stub",
                "lean_file": "OmegaCore/Paper001NormBound.lean",
                "requires_finite": True,
                "blocking": [],
                "enc_ref": None,
            }
        ],
        "killed": [
            {
                "id": "SCP-001-02-002",
                "failure_mode": "enriched_composition_law",
                "kill_axioms": ["AX-001-002"],
            }
        ],
    }


def test_sweepindex_roundtrip():
    d = _one_of_each()
    idx = SweepIndex.from_dict(d)
    assert idx.paper == "001"
    assert isinstance(idx.objects[0], ObjectRec)
    assert isinstance(idx.axioms[0], AxiomRec)
    assert isinstance(idx.packets[0], PacketRec)
    assert isinstance(idx.obligations[0], ObligationRec)
    assert isinstance(idx.lean_targets[0], LeanTargetRec)
    assert isinstance(idx.killed[0], KilledRec)
    # round-trip
    assert idx.to_dict() == d
    # second round-trip is stable
    assert SweepIndex.from_dict(idx.to_dict()).to_dict() == d


def test_frozen_dataclasses():
    rec = ObjectRec(id="OBJ-001-001", name="x", kind="DEFINED", enc_ref=None)
    with pytest.raises(Exception):
        rec.name = "y"  # frozen


def test_validate_rejects_unknown_lean_status():
    d = _one_of_each()
    d["lean_targets"][0]["lean_status"] = "totally_bogus"
    idx = SweepIndex.from_dict(d)
    with pytest.raises(ValueError):
        idx.validate()


def test_validate_rejects_unknown_strength():
    d = _one_of_each()
    d["packets"][0]["strength"] = "MAGIC"
    idx = SweepIndex.from_dict(d)
    with pytest.raises(ValueError):
        idx.validate()


def test_validate_rejects_unknown_status():
    d = _one_of_each()
    d["packets"][0]["status"] = "maybe"
    idx = SweepIndex.from_dict(d)
    with pytest.raises(ValueError):
        idx.validate()


def test_validate_accepts_good():
    SweepIndex.from_dict(_one_of_each()).validate()  # no raise


def test_crosswalk_roundtrip():
    d = {
        "paper": "001",
        "links": [
            {
                "sweep_id": "AX-001-001",
                "enc_id": "ENC-0218",
                "claim_id": "RE1",
                "note": "",
            }
        ],
    }
    cw = Crosswalk.from_dict(d)
    assert isinstance(cw.links[0], CrosswalkLink)
    assert cw.to_dict() == d

"""Task 2: Python normalizer over real run_003 / run_004 state."""

import json
from pathlib import Path


from enc_query.schema import SweepIndex
from enc_query.normalize import normalize

REPO = Path(__file__).resolve().parents[5]
RUN_003 = (
    REPO / "omega_engine/research/omega_structure_sweep/04_model_runs/run_003_paper_001"
)
RUN_004 = (
    REPO / "omega_engine/research/omega_structure_sweep/04_model_runs/run_004_paper_000"
)


def test_run_dir_exists():
    assert RUN_003.is_dir(), RUN_003
    assert (RUN_003 / "state").is_dir()


def test_normalize_run_003_content():
    idx = normalize(RUN_003)
    assert isinstance(idx, SweepIndex)
    idx.validate()

    assert idx.paper == "001"
    assert idx.run_id == "run_003_paper_001"
    # bundle_sha256 lifted from final_synthesis.md front-matter.
    assert idx.bundle_sha256 == (
        "91dba741b9c3f11030fd50e029664f2543731917a6b505be421170bcc115e282"
    )

    assert len(idx.objects) >= 1
    assert len(idx.axioms) >= 1

    # The certified survived packet, with EMBED strength.
    packets = {p.id: p for p in idx.packets}
    assert "SCP-001-02-015" in packets
    scp = packets["SCP-001-02-015"]
    assert scp.status == "survived"
    assert scp.strength == "EMBED"

    # Obligation PO-001-001 present with a lean_target.
    obls = {o.id: o for o in idx.obligations}
    assert "PO-001-001" in obls
    assert obls["PO-001-001"].lean_target == "PO-001-001"

    # Lean target PO-001-001 present.
    lts = {lt.id: lt for lt in idx.lean_targets}
    assert "PO-001-001" in lts
    assert lts["PO-001-001"].lean_status == "theorem_stub"

    # Killed packets carry a failure_mode (DEAD@.. / enriched_composition_law).
    killed = {k.id: k for k in idx.killed}
    assert "SCP-001-02-002" in killed
    assert killed["SCP-001-02-002"].failure_mode  # nonempty


def test_normalize_deterministic_bytes():
    a = normalize(RUN_003).to_dict()
    b = normalize(RUN_003).to_dict()
    assert json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)
    # raw byte stability with the canonical dump used everywhere
    assert json.dumps(a, indent=2) == json.dumps(b, indent=2)


def test_normalize_sorted_lists():
    idx = normalize(RUN_003)
    ids = [o.id for o in idx.objects]
    assert ids == sorted(ids)
    aids = [a.id for a in idx.axioms]
    assert aids == sorted(aids)


def test_normalize_run_004_paper_000():
    idx = normalize(RUN_004)
    idx.validate()
    assert idx.paper == "000"
    assert idx.run_id == "run_004_paper_000"
    packets = {p.id: p for p in idx.packets}
    assert "SCP-000-02-008" in packets
    assert packets["SCP-000-02-008"].status == "survived"
    assert packets["SCP-000-02-008"].strength == "EMBED"

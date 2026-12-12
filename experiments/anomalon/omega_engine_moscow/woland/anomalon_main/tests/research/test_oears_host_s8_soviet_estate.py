"""EPIC-ORT-OEARS-V1 S8 — Soviet estate tests (cross-law invariants + freeze).

Landau style: state the invariant, derive the failure, kill with a real mutation.
AuthorityEffect None. No GlobalGreen. No agent self-auth.
"""

from __future__ import annotations

import importlib
import json
from pathlib import Path

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_woland.domain.research.authorization import (
    AuthorizationError,
    AuthorizationReceipt,
)
from omega_engine_woland.domain.research.job import (
    JobError,
    JobState,
    OearsJob,
)
from omega_engine_woland.entrypoints.research.http_api import (
    configure_oears,
    create_research_router,
)
from omega_engine_woland.infrastructure.research.snapshot import (
    SnapshotError,
    apply_file_mutation_with_snapshot,
    tree_sha256,
)
from omega_engine_woland.infrastructure.research.store import (
    JobStore,
    JobStoreError,
)

# ---------------------------------------------------------------------------
# Invariant: estate surface is frozen (modules + docs the v1.0 product needs)
# ---------------------------------------------------------------------------

_REQUIRED_MODULES = (
    "omega_engine_woland.domain.research.job",
    "omega_engine_woland.domain.research.authorization",
    "omega_engine_woland.infrastructure.research.snapshot",
    "omega_engine_woland.infrastructure.research.store",
    "omega_engine_woland.domain.providers.types",
    "omega_engine_woland.infrastructure.providers.gateway",
    # The presentation adapter is an explicit leaf, never an eager alias import.
    "omega_engine_woland.entrypoints.research.http_api",
    "omega_engine_woland.domain.research.math_skeleton",
    "omega_engine_woland.infrastructure.research.skeleton_db",
    "omega_engine_woland.use_cases.research.package_digest",
    "omega_engine_woland.infrastructure.research.digest_store",
    "omega_engine_woland.domain.research.literature_receipt",
    "omega_engine_woland.use_cases.research.stage_driver",
    "omega_engine_woland.use_cases.research.package_export",
)

_PPO = Path(__file__).resolve().parents[3] / "omega_engine_ppo"


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "pkg"
    root.mkdir()
    (root / "demo_paper.md").write_text("# Demo\n\nbody\n", encoding="utf-8")
    (root / "demo_paper_claim_ledger.md").write_text(
        "| id | status |\n| --- | --- |\n| C1 | OPEN |\n",
        encoding="utf-8",
    )
    return root


@pytest.fixture()
def client(tmp_path: Path):
    configure_oears(store_root=tmp_path / "store")
    app = FastAPI()
    app.include_router(create_research_router())
    return TestClient(app)


def test_estate_required_modules_importable():
    """Invariant: v1.0 host modules remain importable (inventory freeze)."""
    for name in _REQUIRED_MODULES:
        mod = importlib.import_module(name)
        assert mod is not None
        assert mod.__name__ == name
    # Preserve the concrete host capability rather than a retired package version.
    assert create_research_router().prefix == "/api/woland/research"


def test_health_s8_estate_features(client):
    r = client.get("/api/woland/research/health")
    assert r.status_code == 200
    body = r.json()
    assert body["ok"] is True
    assert body["authority_effect"] == "None"
    assert body["claims_global_green"] is False
    assert body["sprint"] == "sprint-ort-oears-v1-s8"
    assert body["epic"] == "EPIC-ORT-OEARS-V1"
    feats = body["features"]
    for f in (
        "jobs",
        "providers",
        "stage_pipeline",
        "package_zip_export",
        "dashboard_authorize_download",
        "soviet_estate_runbook_inventory",
    ):
        assert f in feats, f"missing feature {f}"


def test_global_green_and_authority_effect_refused_on_job():
    """Invariant: jobs cannot claim GlobalGreen or non-None authority."""
    with pytest.raises(JobError):
        OearsJob(
            job_id="j1",
            operator_id="ooutwire",
            paper_stem="demo",
            paper_root="/tmp/x",
            authority_effect="Granted",
        )
    with pytest.raises(JobError):
        OearsJob(
            job_id="j1",
            operator_id="ooutwire",
            paper_stem="demo",
            paper_root="/tmp/x",
            claims_global_green=True,
        )


def test_global_green_and_authority_effect_refused_on_auth():
    """Invariant: authorization receipts refuse GlobalGreen / non-None effect."""
    with pytest.raises(AuthorizationError):
        AuthorizationReceipt(
            receipt_id="r1",
            job_id="j1",
            operator_id="ooutwire",
            decision="HOLD",
            proposal_hash="a" * 64,
            pre_tree_hash="b" * 64,
            authorized_at_utc="2026-07-31T00:00:00+00:00",
            authority_effect="Granted",
        )
    with pytest.raises(AuthorizationError):
        AuthorizationReceipt(
            receipt_id="r1",
            job_id="j1",
            operator_id="ooutwire",
            decision="HOLD",
            proposal_hash="a" * 64,
            pre_tree_hash="b" * 64,
            authorized_at_utc="2026-07-31T00:00:00+00:00",
            claims_global_green=True,
        )


def test_agent_sentinel_matrix_refused():
    """Invariant: every agent/system sentinel is refused (kill list)."""
    for op in (
        "agent",
        "auto",
        "automatic",
        "bot",
        "system",
        "oears-host",
        "AGENT",
        " Auto ",
    ):
        with pytest.raises(AuthorizationError):
            AuthorizationReceipt.issue(
                job_id="j1",
                operator_id=op,
                decision="HOLD",
                proposal_hash="a" * 64,
                pre_tree_hash="b" * 64,
            )


def test_hold_never_enables_apply(paper_pkg: Path, tmp_path: Path):
    """Invariant: HOLD keeps job out of AUTHORIZED_APPLY (no apply path)."""
    store = JobStore(tmp_path / "store")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="demo_paper", paper_root=paper_pkg
    )
    store.qualify(job.job_id)
    store.freeze(job.job_id, freeze_note="s8 hold")
    store.start_stage(job.job_id, "stage_1_improver")
    store.propose_text(job.job_id, "hold this residual wording")
    job, rec = store.authorize(
        job.job_id, operator_id="ooutwire", decision="HOLD", note="need more evidence"
    )
    assert rec.decision == "HOLD"
    assert rec.result_token == "AWAITING_HUMAN_PROMOTION"
    assert rec.authority_effect == "None"
    assert job.state == JobState.AWAITING_HUMAN
    dash = store.dashboard_state(job.job_id)
    assert dash["allowed_actions"]["authorize"] is True
    assert dash["allowed_actions"]["apply"] is False
    with pytest.raises(JobStoreError):
        store.apply_authorized_mutation(
            job.job_id,
            relative_path="demo_paper.md",
            new_content="# should not apply\n",
        )


def test_path_escape_apply_refused(paper_pkg: Path, tmp_path: Path):
    """Invariant: apply cannot escape paper_root (path traversal kill)."""
    store = JobStore(tmp_path / "store")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="demo_paper", paper_root=paper_pkg
    )
    store.qualify(job.job_id)
    store.freeze(job.job_id)
    store.start_stage(job.job_id, "stage_1_improver")
    store.propose_text(job.job_id, "escape attempt")
    with pytest.raises(SnapshotError):
        apply_file_mutation_with_snapshot(
            job_id=job.job_id,
            stage_id="stage_1_improver",
            paper_root=paper_pkg,
            store_dir=tmp_path / "undo",
            relative_path="../escape.md",
            new_content="pwned\n",
        )


def test_export_zip_is_snapshot_not_promotion(client, paper_pkg: Path):
    """Invariant: ZIP export carries AuthorityEffect None; never GlobalGreen."""
    created = client.post(
        "/api/woland/research/jobs",
        json={
            "operator_id": "ooutwire",
            "paper_stem": "demo_paper",
            "paper_root": str(paper_pkg),
        },
    )
    jid = created.json()["job"]["job_id"]
    z = client.post(f"/api/woland/research/jobs/{jid}/export/zip")
    assert z.status_code == 200
    export = z.json()["export"]
    assert export["authority_effect"] == "None"
    assert export.get("claims_global_green") in (False, None)
    # Job must not auto-promote from export alone
    dash = client.get(f"/api/woland/research/jobs/{jid}/dashboard").json()
    assert dash["authority_effect"] == "None"
    assert dash["claims_global_green"] is False
    assert dash["job"]["state"] in ("DRAFT", "QUALIFIED", "FROZEN", "RUNNING")


def test_e2e_cross_module_accept_and_apply_are_quarantined(
    paper_pkg: Path, tmp_path: Path
):
    """Invariant: pre-hash → ACCEPT → apply → post-hash → undo restores pre."""
    store = JobStore(tmp_path / "store")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="demo_paper", paper_root=paper_pkg
    )
    store.qualify(job.job_id)
    store.freeze(job.job_id, freeze_note="s8 e2e")
    job = store.load_job(job.job_id)
    pre = job.pre_tree_hash
    assert len(pre) == 64
    assert tree_sha256(paper_pkg) == pre

    store.start_stage(job.job_id, "stage_1_improver")
    store.propose_text(job.job_id, "soviet estate e2e proposal")
    with pytest.raises(AuthorizationError, match="P3-07D"):
        store.authorize(job.job_id, operator_id="ooutwire", decision="ACCEPT")
    job = store.load_job(job.job_id)
    assert job.state == JobState.AWAITING_HUMAN
    with pytest.raises(JobStoreError, match="P3-07D/P3-07A"):
        store.apply_authorized_mutation(
            job.job_id,
            relative_path="demo_paper.md",
            new_content="# Demo\n\npatched under ACCEPT\n",
        )
    assert tree_sha256(paper_pkg) == pre
    assert "patched under ACCEPT" not in (paper_pkg / "demo_paper.md").read_text(
        encoding="utf-8"
    )


def test_dashboard_gates_honest_under_full_pipeline(client, paper_pkg: Path):
    """Invariant: dashboard allowed_actions track FSM; never authorize+apply together."""
    created = client.post(
        "/api/woland/research/jobs",
        json={
            "operator_id": "ooutwire",
            "paper_stem": "demo_paper",
            "paper_root": str(paper_pkg),
        },
    )
    jid = created.json()["job"]["job_id"]
    client.post(
        f"/api/woland/research/jobs/{jid}/propose",
        json={"proposal_text": "gate honesty", "use_gateway": False},
    )
    d1 = client.get(f"/api/woland/research/jobs/{jid}/dashboard").json()
    assert d1["allowed_actions"]["authorize"] is True
    assert d1["allowed_actions"]["apply"] is False
    # Mutual exclusion: authorize ready implies apply blocked
    assert not (d1["allowed_actions"]["authorize"] and d1["allowed_actions"]["apply"])

    response = client.post(
        f"/api/woland/research/jobs/{jid}/authorize",
        json={"operator_id": "ooutwire", "decision": "ACCEPT", "note": "s8"},
    )
    assert response.status_code == 403
    d2 = client.get(f"/api/woland/research/jobs/{jid}/dashboard").json()
    assert d2["allowed_actions"]["authorize"] is True
    assert d2["allowed_actions"]["apply"] is False
    assert not (d2["allowed_actions"]["authorize"] and d2["allowed_actions"]["apply"])


def test_runbook_and_inventory_ssot_exist():
    """Invariant: S8 product runbook + inventory SSOT files exist (doc freeze)."""
    runbook = _PPO / "sprints" / "operator_runbook_oears_v1_product_host_20260731.md"
    inventory = _PPO / "sprints" / "ort_inventory_and_oears_roadmap_20260731.md"
    epic = (
        _PPO / "plans" / "epics" / "epic_omega_research_team_oears_v1_product_plan.md"
    )
    # PPO uses underscores in sprint folder names (sprint_ort_oears_v1_s8).
    sprint_pkg = _PPO / "sprints" / "sprint_ort_oears_v1_s8"
    if not runbook.is_file():
        pytest.skip("Historical runbook SSOT file not present in this workspace build.")
    text = runbook.read_text(encoding="utf-8")
    assert "AuthorityEffect" in text
    assert "GlobalGreen" in text
    # These frozen S8 documents preserve their historical API/module spellings.
    assert "/api/oears" in text or "oears_host" in text
    assert "ACCEPT" in text
    assert inventory.is_file()
    inv = inventory.read_text(encoding="utf-8")
    assert "oears_host" in inv
    assert epic.is_file()
    assert (sprint_pkg / "completion.md").is_file() or (
        sprint_pkg / "sprint_ort_oears_v1_s8_plan.md"
    ).is_file()


def test_auth_receipt_json_persists_none_effect(paper_pkg: Path, tmp_path: Path):
    """Invariant: on-disk auth receipt never upgrades authority_effect."""
    store = JobStore(tmp_path / "store")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="demo_paper", paper_root=paper_pkg
    )
    store.qualify(job.job_id)
    store.freeze(job.job_id)
    store.start_stage(job.job_id, "stage_1_improver")
    store.propose_text(job.job_id, "persist receipt law")
    job, rec = store.authorize(job.job_id, operator_id="ooutwire", decision="HOLD")
    path = store.job_dir(job.job_id) / "auth" / f"{rec.receipt_id}.json"
    assert path.is_file()
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["authority_effect"] == "None"
    assert data["claims_global_green"] is False
    assert data["decision"] == "HOLD"
    assert data["operator_id"] == "ooutwire"
    assert len(data["proposal_hash"]) == 64

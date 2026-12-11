"""EPIC-ORT-OEARS-V1 S7 — dashboard authorize + download polish."""

from __future__ import annotations

from pathlib import Path

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_woland.entrypoints.research.http_api import (
    configure_oears,
    create_research_router,
)
from omega_engine_woland.infrastructure.research.store import (
    JobStore,
)


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "pkg"
    root.mkdir()
    (root / "demo_paper.md").write_text("# Demo\n\nbody\n", encoding="utf-8")
    return root


@pytest.fixture()
def client(tmp_path: Path):
    configure_oears(store_root=tmp_path / "store")
    app = FastAPI()
    app.include_router(create_research_router())
    return TestClient(app)


def test_health_s7_features(client):
    r = client.get("/api/woland/research/health")
    assert r.status_code == 200
    body = r.json()
    assert body["ok"] is True
    assert body["authority_effect"] == "None"
    assert str(body["sprint"]).startswith("sprint-ort-oears-v1-s")
    assert "dashboard_authorize_download" in body["features"]
    assert body["claims_global_green"] is False


def test_list_jobs_empty_then_populated(client, paper_pkg: Path):
    empty = client.get("/api/woland/research/jobs")
    assert empty.status_code == 200
    assert empty.json()["count"] == 0
    assert empty.json()["authority_effect"] == "None"

    created = client.post(
        "/api/woland/research/jobs",
        json={
            "operator_id": "ooutwire",
            "paper_stem": "demo_paper",
            "paper_root": str(paper_pkg),
        },
    )
    assert created.status_code == 200
    jid = created.json()["job"]["job_id"]

    listed = client.get("/api/woland/research/jobs")
    assert listed.status_code == 200
    assert listed.json()["count"] == 1
    assert listed.json()["jobs"][0]["job_id"] == jid
    assert listed.json()["jobs"][0]["state"] == "DRAFT"


def test_dashboard_gates_quarantine_apply_and_allow_download(client, paper_pkg: Path):
    created = client.post(
        "/api/woland/research/jobs",
        json={
            "operator_id": "ooutwire",
            "paper_stem": "demo_paper",
            "paper_root": str(paper_pkg),
        },
    )
    jid = created.json()["job"]["job_id"]

    d0 = client.get(f"/api/woland/research/jobs/{jid}/dashboard")
    assert d0.status_code == 200
    dash = d0.json()
    assert dash["authority_effect"] == "None"
    assert dash["claims_global_green"] is False
    assert dash["gates"]["requires_human_accept_for_apply"] is True
    assert dash["gates"]["legacy_accept_apply_quarantined"] is True
    assert dash["allowed_actions"]["authorize"] is False
    assert dash["allowed_actions"]["apply"] is False
    assert dash["allowed_actions"]["download_zip"] is False
    assert (
        "propose" in dash["ui_hints"]["primary_next"]
        or "human" in dash["ui_hints"]["primary_next"]
    )

    prop = client.post(
        f"/api/woland/research/jobs/{jid}/propose",
        json={"proposal_text": "tighten C1 residual wording", "use_gateway": False},
    )
    assert prop.status_code == 200
    assert prop.json()["job"]["state"] == "AWAITING_HUMAN"

    pr = client.get(f"/api/woland/research/jobs/{jid}/proposal")
    assert pr.status_code == 200
    assert pr.json()["present"] is True
    assert "tighten C1" in pr.json()["proposal_text"]
    assert len(pr.json()["proposal_hash"]) == 64

    d1 = client.get(f"/api/woland/research/jobs/{jid}/dashboard")
    assert d1.json()["allowed_actions"]["authorize"] is True
    assert d1.json()["allowed_actions"]["apply"] is False
    assert d1.json()["gates"]["awaiting_human"] is True
    assert "REJECT/HOLD" in d1.json()["ui_hints"]["primary_next"]

    # Apply before ACCEPT must fail
    bad = client.post(
        f"/api/woland/research/jobs/{jid}/apply",
        json={"relative_path": "demo_paper.md", "new_content": "# x\n"},
    )
    assert bad.status_code == 400

    auth = client.post(
        f"/api/woland/research/jobs/{jid}/authorize",
        json={
            "operator_id": "ooutwire",
            "decision": "ACCEPT",
            "note": "s7 dashboard review",
        },
    )
    assert auth.status_code == 403

    d2 = client.get(f"/api/woland/research/jobs/{jid}/dashboard")
    assert d2.json()["allowed_actions"]["apply"] is False
    assert d2.json()["gates"]["apply_ready"] is False
    assert d2.json()["job"]["state"] == "AWAITING_HUMAN"

    applied = client.post(
        f"/api/woland/research/jobs/{jid}/apply",
        json={
            "relative_path": "demo_paper.md",
            "new_content": "# Demo\n\npatched after human ACCEPT\n",
        },
    )
    assert applied.status_code == 400

    z = client.post(f"/api/woland/research/jobs/{jid}/export/zip")
    assert z.status_code == 200
    assert z.json()["export"]["authority_effect"] == "None"

    meta = client.get(f"/api/woland/research/jobs/{jid}/export/meta")
    assert meta.status_code == 200
    assert meta.json()["export"]["file_count"] >= 1
    assert meta.json()["download_path"].endswith("/export/download")

    d3 = client.get(f"/api/woland/research/jobs/{jid}/dashboard")
    assert d3.json()["allowed_actions"]["download_zip"] is True
    assert d3.json()["export"]["ready"] is True
    assert d3.json()["export"]["meta"]["zip_sha256"]

    dl = client.get(f"/api/woland/research/jobs/{jid}/export/download")
    assert dl.status_code == 200
    assert dl.headers["content-type"].startswith("application/zip")
    assert len(dl.content) > 20


def test_dashboard_agent_operator_still_refused(client, paper_pkg: Path):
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
        json={"proposal_text": "x", "use_gateway": False},
    )
    bad = client.post(
        f"/api/woland/research/jobs/{jid}/authorize",
        json={"operator_id": "agent", "decision": "ACCEPT", "note": "nope"},
    )
    assert bad.status_code in (400, 403)


def test_store_dashboard_state_unit(tmp_path: Path, paper_pkg: Path):
    store = JobStore(tmp_path / "s")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="demo_paper", paper_root=paper_pkg
    )
    dash = store.dashboard_state(job.job_id)
    assert dash["schema_version"] == "omega.oears.dashboard_state.v0"
    assert str(dash["sprint"]).startswith("sprint-ort-oears-v1-s")
    assert dash["allowed_actions"]["authorize"] is False
    assert dash["gates"]["authority_effect"] == "None"


def test_oears_shell_template_has_authorize_download_surface():
    """Template presence gate for S7 UI polish (not a browser E2E)."""
    root = Path(__file__).resolve().parents[3]
    html = (root / "web_dashboard" / "templates" / "oears.html").read_text(
        encoding="utf-8"
    )
    assert "Human authorize" in html or "authorize" in html.lower()
    assert "/dashboard" in html
    assert "btn_accept" in html
    assert "btn_download" in html
    assert "proposal_preview" in html
    assert "export_meta" in html
    assert "GlobalGreen" in html
    assert "AuthorityEffect" in html

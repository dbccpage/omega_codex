"""EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s1 — job FSM, snapshot, authorize, undo."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_woland.domain.research.authorization import (
    AuthorizationError,
    AuthorizationReceipt,
)
from omega_engine_woland.domain.research.job import (
    JobError,
    JobState,
    OearsJob,
)
from omega_engine_woland.infrastructure.research.snapshot import (
    restore_undo_tarball,
    tree_sha256,
    write_undo_tarball,
)
from omega_engine_woland.infrastructure.research.store import (
    JobStore,
    JobStoreError,
)


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "demo_paper"
    root.mkdir()
    (root / "demo_paper.md").write_text("# Demo\n\nbody\n", encoding="utf-8")
    (root / "demo_paper_claim_ledger.md").write_text(
        "| id | status |\n| --- | --- |\n| C1 | OPEN |\n",
        encoding="utf-8",
    )
    return root


def test_illegal_transition_refused():
    job = OearsJob.create(
        operator_id="ooutwire", paper_stem="demo", paper_root="/tmp/x"
    )
    with pytest.raises(JobError):
        job.propose(proposal_hash="a" * 64)


def test_agent_operator_refused():
    with pytest.raises(AuthorizationError):
        AuthorizationReceipt.issue(
            job_id="j1",
            operator_id="agent",
            decision="HOLD",
            proposal_hash="b" * 64,
            pre_tree_hash="c" * 64,
        )


def test_tree_hash_stable(paper_pkg: Path):
    h1 = tree_sha256(paper_pkg)
    h2 = tree_sha256(paper_pkg)
    assert h1 == h2
    assert len(h1) == 64
    (paper_pkg / "demo_paper.md").write_text("# Demo\n\nchanged\n", encoding="utf-8")
    assert tree_sha256(paper_pkg) != h1


def test_undo_tarball_roundtrip(paper_pkg: Path, tmp_path: Path):
    before = tree_sha256(paper_pkg)
    tar = tmp_path / "u.tar.gz"
    write_undo_tarball(paper_pkg, tar)
    (paper_pkg / "demo_paper.md").write_text("MUTATED\n", encoding="utf-8")
    assert tree_sha256(paper_pkg) != before
    restore_undo_tarball(tar, paper_pkg)
    assert tree_sha256(paper_pkg) == before


def test_full_job_accept_and_apply_are_quarantined(paper_pkg: Path, tmp_path: Path):
    store = JobStore(tmp_path / "store")
    job = store.create_job(
        operator_id="ooutwire",
        paper_stem="demo_paper",
        paper_root=paper_pkg,
    )
    assert job.state == JobState.DRAFT
    store.qualify(job.job_id)
    store.freeze(job.job_id, freeze_note="fixture freeze")
    job = store.load_job(job.job_id)
    assert job.state == JobState.FROZEN
    assert len(job.pre_tree_hash) == 64
    pre = job.pre_tree_hash

    store.start_stage(job.job_id, "stage_1_improver")
    store.propose_text(job.job_id, "propose: fix claim C1 wording")
    job = store.load_job(job.job_id)
    assert job.state == JobState.AWAITING_HUMAN

    with pytest.raises(JobStoreError):
        store.apply_authorized_mutation(
            job.job_id,
            relative_path="demo_paper.md",
            new_content="# Demo\n\npatched by agent without auth\n",
        )

    with pytest.raises(AuthorizationError, match="P3-07D"):
        store.authorize(
            job.job_id, operator_id="ooutwire", decision="ACCEPT", note="ok"
        )
    job = store.load_job(job.job_id)
    assert job.state == JobState.AWAITING_HUMAN
    assert list((store.job_dir(job.job_id) / "auth").iterdir()) == []
    with pytest.raises(JobStoreError, match="P3-07D/P3-07A"):
        store.apply_authorized_mutation(
            job.job_id,
            relative_path="demo_paper.md",
            new_content="# Demo\n\npatched after human auth\n",
        )
    assert tree_sha256(paper_pkg) == pre
    assert "patched after human auth" not in (paper_pkg / "demo_paper.md").read_text(
        encoding="utf-8"
    )


def test_reject_fails_job(paper_pkg: Path, tmp_path: Path):
    store = JobStore(tmp_path / "store2")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="demo_paper", paper_root=paper_pkg
    )
    store.qualify(job.job_id)
    store.freeze(job.job_id)
    store.start_stage(job.job_id, "stage_0_redteam")
    store.propose_text(job.job_id, "bad proposal")
    job, rec = store.authorize(
        job.job_id, operator_id="ooutwire", decision="REJECT", note="nope"
    )
    assert rec.decision == "REJECT"
    assert job.state == JobState.FAILED


def test_global_green_refused_on_job(paper_pkg: Path):
    with pytest.raises(JobError):
        OearsJob(
            job_id="x",
            operator_id="ooutwire",
            paper_stem="s",
            paper_root=str(paper_pkg),
            claims_global_green=True,
        )


def test_persistence_roundtrip(paper_pkg: Path, tmp_path: Path):
    store = JobStore(tmp_path / "store3")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="demo_paper", paper_root=paper_pkg
    )
    store.qualify(job.job_id)
    j2 = store.load_job(job.job_id)
    assert j2.state == JobState.QUALIFIED
    data = json.loads(
        (store.job_dir(job.job_id) / "job.json").read_text(encoding="utf-8")
    )
    assert data["authority_effect"] == "None"

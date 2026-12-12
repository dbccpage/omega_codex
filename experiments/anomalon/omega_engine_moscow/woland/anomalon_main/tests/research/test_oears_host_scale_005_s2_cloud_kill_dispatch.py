"""SCALE-005 S2 — cloud_kill_dispatch admit/kill/no-auto-resume/path escape."""

from __future__ import annotations

import pytest

from omega_engine_woland.entrypoints.research.cloud_kill_dispatch import (
    AUTHORITY_EFFECT,
    CloudJobSpec,
    CloudKillDispatcher,
    CloudKillDispatchError,
    path_within_allowed_roots,
)


def test_dispatch_lake_fixture() -> None:
    d = CloudKillDispatcher()
    rec = d.admit_and_dispatch(
        CloudJobSpec(
            kind="lake",
            work_path="omega_engine/lean4",
            command="lake build PaperPO000",
            budget_microusd=50_000,
        )
    )
    assert rec.status == "DISPATCHED"
    assert rec.kill_domain == "required"
    assert rec.deploys_worker is False
    assert rec.authority_effect == AUTHORITY_EFFECT
    assert rec.auto_resume is False
    assert rec.kill_handle.startswith("kill:")


def test_kill_then_refuse_auto_resume() -> None:
    d = CloudKillDispatcher()
    rec = d.admit_and_dispatch(
        CloudJobSpec(
            kind="cargo",
            work_path="omega_engine",
            command="cargo test -j 1 -p omega_contracts",
        )
    )
    killed = d.kill(rec.job_id)
    assert killed.status == "KILLED"
    with pytest.raises(CloudKillDispatchError, match="auto-resume"):
        d.refuse_auto_resume(rec.job_id)


def test_auto_resume_on_spec_refused() -> None:
    with pytest.raises(CloudKillDispatchError, match="auto_resume"):
        CloudJobSpec(
            kind="panel",
            work_path="omega_engine_woland",
            command="fixture",
            auto_resume=True,
        )


def test_kill_domain_must_be_required() -> None:
    with pytest.raises(CloudKillDispatchError, match="kill_domain"):
        CloudJobSpec(
            kind="lake",
            work_path="omega_engine/lean4",
            command="lake build X",
            kill_domain="optional",
        )


def test_path_escape_refused() -> None:
    d = CloudKillDispatcher()
    with pytest.raises(CloudKillDispatchError, match="path escape"):
        d.admit_and_dispatch(
            CloudJobSpec(
                kind="cargo",
                work_path="/etc/passwd",
                command="echo no",
            )
        )


def test_path_within_allowed() -> None:
    assert path_within_allowed_roots("omega_engine/lean4") is True
    assert path_within_allowed_roots("C:/totally/elsewhere/secret") is False


def test_cost_kill() -> None:
    d = CloudKillDispatcher()
    rec = d.admit_and_dispatch(
        CloudJobSpec(
            kind="panel",
            work_path="omega_engine_py",
            command="fixture_panel",
            budget_microusd=1,
        )
    )
    ck = d.cost_kill(rec.job_id)
    assert ck.status == "COST_KILLED"
    assert ck.authority_effect == AUTHORITY_EFFECT

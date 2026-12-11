"""Council notice digest, addressees, and the null spine default. AuthorityEffect: None."""

from __future__ import annotations

import subprocess
from fractions import Fraction
from pathlib import Path

import pytest
import yaml

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    CouncilSeat,
    DecisionContext,
    content_digest,
)
from omega_engine_governance.domain.council_deliberation.decision_verification import (
    verify_bound_council_decision,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.domain.council_notice import (
    NOTICE_COUNCILS,
    CouncilNoticeV1,
    NoticeSnapshotV1,
)
from omega_engine_woland.infrastructure.experiments.council_notice import (
    GitTrackedCouncilNotice,
    NullCouncilNotice,
)
from omega_engine_woland.runtime import build_woland_spine
from omega_engine_woland.tests.spine.test_connection_matrix import _research_woland

REPO = Path(__file__).resolve().parents[3]
COUNCILS = "omega_engine_governance/anomalon_councils/documentation/councils.yaml"


def _context(notice: CouncilNoticeV1) -> DecisionContext:
    return DecisionContext(
        council_id="cc",
        roster_revision="woland-notice-test",
        seats=(CouncilSeat("seat-a", Fraction(1)),),
        motion_id=notice.notice_id,
        motion_revision=1,
        motion_digest=Digest.sha256(notice.motion_sha256),
        evidence_digest=content_digest(b"evidence"),
        contract_digest=content_digest(b"contract"),
        policy_id="standard-proposal-v1",
    )


def _git_repo(tmp_path: Path, tracked: tuple[str, ...]) -> Path:
    repo = tmp_path / "repo"
    repo.mkdir()
    commands = (
        ["git", "init"],
        ["git", "config", "user.email", "notice-test@example.com"],
        ["git", "config", "user.name", "notice-test"],
        ["git", "config", "core.autocrlf", "false"],
    )
    for command in commands:
        subprocess.run(command, cwd=repo, check=True, capture_output=True, text=True)
    for rel in tracked:
        path = repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("x = 1\n", encoding="utf-8", newline="\n")
    subprocess.run(["git", "add", "--", *tracked], cwd=repo, check=True, capture_output=True, text=True)
    subprocess.run(
        ["git", "commit", "-m", "init"], cwd=repo, check=True, capture_output=True, text=True
    )
    return repo


def test_notice_digest_is_the_governance_content_digest():
    n = CouncilNoticeV1.build(run_key="bout:r1", changed_paths=("omega_engine_woland/runtime.py",))
    again = CouncilNoticeV1.build(run_key="bout:r1", changed_paths=("omega_engine_woland/runtime.py",))
    assert n.motion_text == again.motion_text
    assert Digest.sha256(n.motion_sha256) == content_digest(n.motion_text.encode())


def test_notice_motion_verifies_and_tampering_is_refused():
    n = CouncilNoticeV1.build(run_key="bout:r1", changed_paths=("omega_engine_woland/runtime.py",))
    ctx = _context(n)
    kw = dict(
        session_id="woland-notice",
        expected_context_digest=ctx.digest,
        authenticator=ConfiguredVoteAuthenticator(()),
    )
    verify_bound_council_decision(CouncilDecision(ctx), motion_text=n.motion_text, **kw)
    with pytest.raises(DomainInvariantError, match="MOTION_CONTENT_MISMATCH"):
        verify_bound_council_decision(CouncilDecision(ctx), motion_text=n.motion_text + " ", **kw)


def test_addressees_exist_in_councils_yaml():
    document = yaml.safe_load((REPO / COUNCILS).read_text(encoding="utf-8"))
    councils = document["councils"] if isinstance(document, dict) else document
    ids = {c["id"] for c in councils}
    assert set(NOTICE_COUNCILS) == {"cc", "logos", "nous", "technitai"} <= ids


def test_git_notice_emits_only_for_tracked_woland_changes(tmp_path):
    repo = _git_repo(tmp_path, tracked=("omega_engine_woland/a.py", "docs/b.md"))
    port = GitTrackedCouncilNotice(repo, sink=repo / "_ic" / "woland" / "council_notices.jsonl")
    snap = port.before_run().unwrap()
    (repo / "omega_engine_woland/a.py").write_text("x = 2\n", encoding="utf-8", newline="\n")
    (repo / "docs/b.md").write_text("changed\n", encoding="utf-8", newline="\n")
    notice = port.after_run(snap, run_key="bout:r1").unwrap()
    assert notice.changed_paths == ("omega_engine_woland/a.py",)
    assert notice.addressed_councils == NOTICE_COUNCILS
    assert notice.authority_effect == "None"


def test_spine_default_is_null_and_emits_nothing(tmp_path):
    spine = build_woland_spine(repo_root=tmp_path)
    assert type(spine.council_notice) is NullCouncilNotice
    _research_woland(repo_root=tmp_path).run_bout("o", "notice-default").unwrap()
    assert not (tmp_path / "_ic" / "woland" / "council_notices.jsonl").exists()


def test_notice_failure_is_a_residual_not_an_outcome_change(tmp_path):
    class _FailingNotice:
        def before_run(self):
            return Ok(NoticeSnapshotV1())

        def after_run(self, snapshot, *, run_key):
            return Err(Refusal("COUNCIL_NOTICE_FAILED", "injected failure", "test"))

    base = _research_woland(repo_root=tmp_path).run_bout("o", "notice-base").unwrap()
    spine = build_woland_spine(repo_root=tmp_path, council_notice=_FailingNotice())
    failed = _research_woland(spine=spine).run_bout("o", "notice-fail").unwrap()
    assert "COUNCIL_NOTICE_FAILED" in [r.code for r in failed.estate_residuals]
    assert (failed.outcome.status, failed.routing_terminal) == (
        base.outcome.status,
        base.routing_terminal,
    )

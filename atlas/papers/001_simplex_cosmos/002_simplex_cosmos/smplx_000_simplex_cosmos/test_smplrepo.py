"""
Pytest unit tests for SimplexRepoDecisionToy (Non-Authoritative Teaching Fixture).
"""

from smplrepo import (
    RefusalTerminal,
    SimplexRepoDecisionToy,
    ToyLeaseFixture,
    ToyRepoStateFixture,
    VerdictKind,
)


def test_toy_zero_flags_fixture():
    repo = ToyRepoStateFixture(main_sha="sha_001", policy_digest="v1")
    toy = SimplexRepoDecisionToy(repo)
    lease = ToyLeaseFixture(task_id="t1", base_sha="sha_001", allowed_paths={"a.py"})

    verdict = toy.evaluate_toy_flags(
        lease=lease,
        candidate_policy_digest="v1",
        reviewer_state="APPROVED",
    )

    assert verdict.kind == VerdictKind.FIXTURE_ZERO_FLAGS


def test_toy_policy_mismatch_flag():
    repo = ToyRepoStateFixture(main_sha="sha_001", policy_digest="v1")
    toy = SimplexRepoDecisionToy(repo)
    lease = ToyLeaseFixture(task_id="t1", base_sha="sha_001", allowed_paths={"a.py"})

    verdict = toy.evaluate_toy_flags(
        lease=lease,
        candidate_policy_digest="v2_changed",
        reviewer_state="APPROVED",
    )

    assert verdict.kind == VerdictKind.TYPED_REFUSAL
    assert verdict.refusal == RefusalTerminal.POLICY_VERSION_MISMATCH

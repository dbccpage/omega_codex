"""
Simplex Repo (SMPLX-005) Non-Authoritative Teaching Fixture & Toy Model.

WARNING: THIS IS A NON-AUTHORITATIVE DEMO FIXTURE.
It performs NO git operations, NO cryptographic signature verification,
NO lease validation, and NO mathematical cochain/quotient calculations.
All real lander security resides in the Rust implementation.
"""

from dataclasses import dataclass
from enum import Enum, auto
from typing import List, Optional, Set


class RefusalTerminal(Enum):
    NONE = auto()
    LANDING_FENCED = auto()
    POLICY_VERSION_MISMATCH = auto()
    APPROVAL_DISMISSED = auto()
    UNAUTHORIZED_LANDING = auto()


class VerdictKind(Enum):
    FIXTURE_ZERO_FLAGS = auto()  # Indicates 4 mock boolean flags are False (NOT a security authorization)
    TYPED_REFUSAL = auto()


@dataclass(frozen=True)
class ToyLeaseFixture:
    task_id: str
    base_sha: str
    allowed_paths: Set[str]


@dataclass
class ToyRepoStateFixture:
    main_sha: str
    policy_digest: str = "toy_policy_v1"
    valid_operator_signatures: Set[str] = None

    def __post_init__(self):
        if self.valid_operator_signatures is None:
            self.valid_operator_signatures = set()


@dataclass
class ToyDefectFlags:
    path_conflicts: List[str]
    policy_mismatch: bool
    approval_invalid: bool
    unauthenticated_operator_action: bool

    def zero_flags(self) -> bool:
        return (
            len(self.path_conflicts) == 0
            and not self.policy_mismatch
            and not self.approval_invalid
            and not self.unauthenticated_operator_action
        )


@dataclass
class ToyVerdict:
    kind: VerdictKind
    refusal: RefusalTerminal = RefusalTerminal.NONE
    message: str = ""


class SimplexRepoDecisionToy:
    """
    Non-authoritative decision toy for generating elementary UI mock scenarios.
    DO NOT USE FOR PRODUCTION LANDING OR AUTHORIZATION.
    """

    def __init__(self, repo_state: ToyRepoStateFixture):
        self.state = repo_state

    def evaluate_toy_flags(
        self,
        lease: ToyLeaseFixture,
        candidate_policy_digest: str,
        reviewer_state: str,
        operator_signature: Optional[str] = None,
    ) -> ToyVerdict:
        """Evaluates 4 simple mock boolean flags for teaching/demo purposes."""
        policy_mismatch = candidate_policy_digest != self.state.policy_digest
        approval_invalid = reviewer_state not in ("APPROVED", "OPERATOR_SIGNED")

        unauthenticated = False
        if reviewer_state == "OPERATOR_SIGNED":
            if not operator_signature or operator_signature not in self.state.valid_operator_signatures:
                unauthenticated = True

        flags = ToyDefectFlags(
            path_conflicts=[],
            policy_mismatch=policy_mismatch,
            approval_invalid=approval_invalid,
            unauthenticated_operator_action=unauthenticated,
        )

        if flags.zero_flags():
            return ToyVerdict(
                kind=VerdictKind.FIXTURE_ZERO_FLAGS,
                message="Mock fixture flags are all False (Demo Only).",
            )

        if flags.policy_mismatch:
            return ToyVerdict(
                kind=VerdictKind.TYPED_REFUSAL,
                refusal=RefusalTerminal.POLICY_VERSION_MISMATCH,
                message="Toy policy mismatch flag set.",
            )

        if flags.unauthenticated_operator_action:
            return ToyVerdict(
                kind=VerdictKind.TYPED_REFUSAL,
                refusal=RefusalTerminal.UNAUTHORIZED_LANDING,
                message="Toy operator signature flag set.",
            )

        return ToyVerdict(
            kind=VerdictKind.TYPED_REFUSAL,
            refusal=RefusalTerminal.APPROVAL_DISMISSED,
            message="Toy approval flag set.",
        )

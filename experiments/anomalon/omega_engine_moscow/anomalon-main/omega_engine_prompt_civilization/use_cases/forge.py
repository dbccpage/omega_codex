"""Prompt mutation and population policy engine.

Enforces:
- F-PROMPT-03: Mutation operator cannot self-admit.
- F-BIO-03: Protected spans are immutable (zero-width insertion or edit inside protected span raises PROTECTED_SPAN_MUTATION_REFUSED).
- F-BIO-05: Reserves use largest-remainder allocation (sums to N; exactly 6/3/1 at N=10).
- F-META-01: Meta proposals take effect only in a future external epoch.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Set, Tuple

from ..domain.models import ProtectedSpanV1


@dataclass(frozen=True)
class MutationOperatorCandidateV1:
    """Candidate mutation operator editing governed prompt material only."""
    operator_id: str
    target_span: str

    def attempt_self_admission(self, target_genome_id: str) -> None:
        raise PermissionError(
            f"SELF_ADMISSION_REFUSED: Mutation operator {self.operator_id} cannot self-admit"
        )


class PromptMutationEngineV1:
    """Engine applying prompt mutations with immutable protected span fences."""

    def apply_mutation(
        self,
        *,
        original_bytes: bytes,
        protected_spans: Sequence[ProtectedSpanV1],
        edit_start_byte: int,
        edit_end_byte: int,
        replacement_bytes: bytes,
    ) -> bytes:
        from ..ffi import get_default_host

        payload = {
            "operation": "apply_mutation",
            "original_bytes_hex": original_bytes.hex(),
            "edit_start_byte": edit_start_byte,
            "edit_end_byte": edit_end_byte,
            "replacement_bytes_hex": replacement_bytes.hex(),
            "protected_spans": [
                {"name": s.name, "start_byte": s.start_byte, "end_byte": s.end_byte}
                for s in protected_spans
            ],
        }
        res = get_default_host().invoke_runtime("prompt_civilization", payload)
        if hasattr(res, "is_err") and res.is_err:
            ref = res.unwrap_err()
            code = getattr(ref, "code", "")
            msg = getattr(ref, "message", str(ref))
            if "INDEX_OUT_OF_BOUNDS" in code or "INDEX_OUT_OF_BOUNDS" in msg:
                raise ValueError(msg)
            if "PROTECTED_SPAN_MUTATION_REFUSED" in code or "PROTECTED_SPAN_MUTATION_REFUSED" in msg:
                raise PermissionError(msg)
            raise RuntimeError(f"{code}: {msg}")
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        if not outcome.get("success"):
            err = outcome.get("error") or "Unknown error"
            raise RuntimeError(f"PROMPT_CIVILIZATION_ERROR: {err}")
        result = outcome.get("result", {})
        refusal = result.get("refusal")
        if refusal:
            code = refusal.get("code", "")
            msg = refusal.get("message", "")
            if "INDEX_OUT_OF_BOUNDS" in code or "INDEX_OUT_OF_BOUNDS" in msg:
                raise ValueError(msg)
            if "PROTECTED_SPAN_MUTATION_REFUSED" in code or "PROTECTED_SPAN_MUTATION_REFUSED" in msg:
                raise PermissionError(msg)
            raise RuntimeError(f"{code}: {msg}")
        val = result["outcome"]["value"]
        return bytes.fromhex(val["mutated_bytes_hex"])


class PopulationPolicyV1:
    """Ecological reserve policy using largest-remainder integer allocation."""

    FRACTIONS: Dict[str, Fraction] = {
        "Front": Fraction(3, 5),
        "Unmeasured": Fraction(3, 10),
        "Baseline": Fraction(1, 10),
    }

    BUCKET_ORDER: Tuple[str, ...] = ("Front", "Unmeasured", "Baseline")

    def allocate_reserves(self, cap: int) -> Dict[str, int]:
        from ..ffi import get_default_host

        payload = {"operation": "allocate_reserves", "cap": cap}
        res = get_default_host().invoke_runtime("prompt_civilization", payload)
        if hasattr(res, "is_err") and res.is_err:
            ref = res.unwrap_err()
            raise RuntimeError(f"{getattr(ref, 'code', 'ERROR')}: {getattr(ref, 'message', str(ref))}")
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        if not outcome.get("success"):
            err = outcome.get("error") or "Unknown error"
            raise RuntimeError(f"PROMPT_CIVILIZATION_ERROR: {err}")
        result = outcome.get("result", {})
        refusal = result.get("refusal")
        if refusal:
            raise RuntimeError(f"{refusal.get('code')}: {refusal.get('message')}")
        val = result["outcome"]["value"]
        return dict(val["allocations"])


@dataclass(frozen=True)
class MetaOperatorProposalV1:
    """Proposal for meta-operator (checker, judge, fixture bank) evolution."""
    proposal_id: str
    proposed_checker_set: str
    target_evaluation_epoch: int


class MetaProposalRefusal(Exception):
    """Typed refusal from the meta-proposal registry (GV-05). ``code`` is stable."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


class MetaProposalRegistryV1:
    """Registry maintaining active checker sets frozen per epoch.

    Nonclaim: ``enact_epoch`` is an unauthenticated method call. The trust root
    for enactment is the owner's merge (decision D7); nothing here signs or
    authenticates.
    """

    def __init__(self, current_epoch: int = 5, default_checker: str = "checker_set_v1") -> None:
        self.current_epoch = current_epoch
        self.default_checker = default_checker
        self.enacted_epochs: Set[int] = {current_epoch}
        self._proposals: List[MetaOperatorProposalV1] = []

    def register_proposal(self, proposal: MetaOperatorProposalV1) -> None:
        """Register a proposal for a later, unenacted epoch; it is never active at once."""
        target = proposal.target_evaluation_epoch
        if target in self.enacted_epochs:
            raise MetaProposalRefusal(
                "META_PROPOSAL_EPOCH_ENACTED",
                f"epoch {target} is already enacted; its checker set is frozen",
            )
        if target <= self.current_epoch:
            raise MetaProposalRefusal(
                "META_PROPOSAL_EPOCH_NOT_FUTURE",
                f"epoch {target} is not later than the current epoch {self.current_epoch}",
            )
        self._proposals.append(proposal)

    def enact_epoch(self, epoch: int) -> None:
        self.enacted_epochs.add(epoch)

    def get_active_checker_set(self, for_epoch: int) -> str:
        if for_epoch not in self.enacted_epochs:
            raise MetaProposalRefusal(
                "EPOCH_NOT_ENACTED",
                f"epoch {for_epoch} is not enacted; its checker set requires external enactment",
            )

        for p in self._proposals:
            if for_epoch == p.target_evaluation_epoch:
                return p.proposed_checker_set
        return self.default_checker


__all__ = [
    "MetaOperatorProposalV1",
    "MetaProposalRefusal",
    "MetaProposalRegistryV1",
    "MutationOperatorCandidateV1",
    "PopulationPolicyV1",
    "PromptMutationEngineV1",
]

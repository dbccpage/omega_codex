"""Wire views of the native simplicial retraction loop (omega_homology::tree_cochain_loop).

The turn loop, stationary-loop count, verdict, evidence digest and claim
hygiene text are computed by the host action ``pfp_cochain_retraction_loop``.
The hook holds its configuration and counters; the host returns the updated
counters and they are written back. A host refusal raises
``TreeCochainRefusal`` with the native code; there is no Python fallback.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Literal, Mapping, Optional

from .simplicial_cochain import (
    CochainCarrier,
    CochainGradientResult,
    Simplicial1Cochain,
    SimplicialCochainGradientSolver,
    _claims_wire,
    _number,
)
from .tree_cochain_port import call_tree_cochain


@dataclass(frozen=True)
class SimplicialTurnRecord:
    """One turn of the simplicial retraction loop, as the host recorded it."""

    turn_index: int
    move_type: str
    claims_snapshot: dict[str, str]
    holonomy_sum: Fraction
    is_descent: bool
    is_exact: bool
    stationary_loop_detected: bool
    hook_injected: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return all(getattr(self, n) == getattr(other, n) for n in self.__dataclass_fields__)

    @classmethod
    def from_wire(cls, row: Mapping[str, Any]) -> "SimplicialTurnRecord":
        return cls(
            turn_index=row["turn_index"],
            move_type=row["move_type"],
            claims_snapshot={k: v for k, v in row["claims_snapshot"]},
            holonomy_sum=Fraction(row["holonomy_sum"]),
            is_descent=row["is_descent"],
            is_exact=row["is_exact"],
            stationary_loop_detected=row["stationary_loop_detected"],
            hook_injected=row["hook_injected"],
        )


@dataclass(frozen=True)
class SimplicialRetractionReceipt:
    """Decoded host receipt of one simplicial retraction loop."""

    task_id: str
    complex_id: str
    vertex_count: int
    edge_count: int
    cycle_rank: int
    mode: str
    turns_count: int
    initial_holonomy_sum: Fraction
    final_holonomy_sum: Fraction
    stationary_loops: int
    terminal_verdict: str
    loop_prevented: bool
    injections_count: int
    turns: tuple[SimplicialTurnRecord, ...]
    evidence_sha256: str
    claim_hygiene: dict[str, str]
    authority_effect: Literal["None"] = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return all(getattr(self, n) == getattr(other, n) for n in self.__dataclass_fields__)

    @classmethod
    def from_wire(cls, row: Mapping[str, Any]) -> "SimplicialRetractionReceipt":
        return cls(
            task_id=row["task_id"],
            complex_id=row["complex_id"],
            vertex_count=row["vertex_count"],
            edge_count=row["edge_count"],
            cycle_rank=row["cycle_rank"],
            mode=row["mode"],
            turns_count=row["turns_count"],
            initial_holonomy_sum=Fraction(row["initial_holonomy_sum"]),
            final_holonomy_sum=Fraction(row["final_holonomy_sum"]),
            stationary_loops=row["stationary_loops"],
            terminal_verdict=row["terminal_verdict"],
            loop_prevented=row["loop_prevented"],
            injections_count=row["injections_count"],
            turns=tuple(SimplicialTurnRecord.from_wire(t) for t in row["turns"]),
            evidence_sha256=row["evidence_sha256"],
            claim_hygiene={k: v for k, v in row["claim_hygiene"]},
            authority_effect="None",
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "task_id": self.task_id,
            "complex_id": self.complex_id,
            "vertex_count": self.vertex_count,
            "edge_count": self.edge_count,
            "cycle_rank": self.cycle_rank,
            "mode": self.mode,
            "turns_count": self.turns_count,
            "initial_holonomy_sum": _number(str(self.initial_holonomy_sum)),
            "final_holonomy_sum": _number(str(self.final_holonomy_sum)),
            "stationary_loops": self.stationary_loops,
            "terminal_verdict": self.terminal_verdict,
            "loop_prevented": self.loop_prevented,
            "injections_count": self.injections_count,
            "evidence_sha256": self.evidence_sha256,
            "claim_hygiene": self.claim_hygiene,
            "authority_effect": self.authority_effect,
        }


class CochainGradientInjectionHook:
    """Configuration and counters of the host's gradient injection hook.

    ``inject_mode`` is ``always``, ``on_stationary_loop`` (inject once the
    stationary count reaches the threshold) or ``disabled``. The counters carry
    over between loops that share one hook.
    """

    def __init__(
        self,
        *,
        enabled: bool = True,
        stationary_loop_threshold: int = 3,
        inject_mode: Literal["always", "on_stationary_loop", "disabled"] = "always",
    ) -> None:
        self.enabled = enabled
        self.stationary_loop_threshold = stationary_loop_threshold
        self.inject_mode = inject_mode
        self.stationary_loops: int = 0
        self.turns_evaluated: int = 0
        self.injections_count: int = 0

    def to_wire(self) -> dict[str, Any]:
        return {
            "enabled": self.enabled,
            "stationary_loop_threshold": self.stationary_loop_threshold,
            "inject_mode": self.inject_mode,
            "stationary_loops": self.stationary_loops,
            "turns_evaluated": self.turns_evaluated,
            "injections_count": self.injections_count,
        }

    def inspect(self, complex_obj: CochainCarrier, cochain: Simplicial1Cochain) -> CochainGradientResult:
        """The host's chord repair for the current complex and cochain."""
        return SimplicialCochainGradientSolver.solve_gradient(complex_obj, cochain)

    def generate_prompt_guidance(self, result: CochainGradientResult) -> str:
        """The host-written hint text carried by the result."""
        return result.prompt_guidance


def run_simplicial_retraction_loop(
    *,
    task_id: str,
    complex_obj: CochainCarrier,
    initial_claims: dict[tuple[str, str], Fraction],
    mode: Literal["unhinted", "hinted"] = "hinted",
    max_turns: int = 15,
    hook: Optional[CochainGradientInjectionHook] = None,
) -> SimplicialRetractionReceipt:
    """Run the host's turn loop: hinted turns inject the full chord repair,
    unhinted turns cut the first chord by one."""
    Simplicial1Cochain(initial_claims)
    answer = call_tree_cochain(
        "pfp_cochain_retraction_loop",
        {
            "task_id": task_id,
            "carrier": complex_obj.to_wire(),
            "claims": _claims_wire(initial_claims),
            "mode": mode,
            "max_turns": max_turns,
            "hook": None if hook is None else hook.to_wire(),
        },
    )
    if hook is not None:
        counters = answer["hook"]
        hook.stationary_loops = counters["stationary_loops"]
        hook.turns_evaluated = counters["turns_evaluated"]
        hook.injections_count = counters["injections_count"]
    return SimplicialRetractionReceipt.from_wire(answer["receipt"])


__all__ = [
    "CochainGradientInjectionHook",
    "SimplicialRetractionReceipt",
    "SimplicialTurnRecord",
    "run_simplicial_retraction_loop",
]

"""Packet fidelity: the 7-clause predicate ``F(s, P)`` (spine §1.4).

A seed ``s`` is the structured task a request intends; a packet ``P`` is the
formal object the verifier checks. ``fidelity(seed, packet)`` returns the packet
on success, or a typed :class:`Refusal` naming the FIRST failing clause (in
spine order 1..7).

This is a DECIDABLE conjunction of finite typed field comparisons (spine §1.4
Theorem). It mints NO authority: a faithful packet is only faithful *relative to
its seed*; it is not an Omega authority claim. Absence of a seed yields the
:data:`FIDELITY_NOT_CLAIMED` sentinel -- explicitly NOT a pass.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, FrozenSet, Optional

from omega_types.refusal import Refusal, Result

from omega_types.evidence import EvidenceCeiling, allowed_evidence


# Distinct third state: no seed supplied => no fidelity claim (NOT a pass).
class _FidelityNotClaimed:
    def __repr__(self) -> str:  # pragma: no cover - trivial
        return "FidelityNotClaimed"


FIDELITY_NOT_CLAIMED = _FidelityNotClaimed()


def _norm_constraints(c: FrozenSet[str]) -> FrozenSet[str]:
    """Canonical normalization of a constraint set (spine §1.4 cl.2, ``Norm``)."""
    return frozenset(s.strip().lower() for s in c)


@dataclass(frozen=True)
class Seed:
    """Structured seed schema (spine §1.4 Definitions): the 7 fidelity fields.

    ``family``/``instance``/``carrier`` form the task identity; the remaining
    fields are the authority surface a faithful packet may narrow but never
    silently expand.
    """

    family: str
    instance: str
    carrier: str
    constraints: FrozenSet[str] = field(default_factory=frozenset)
    protected_boundary: Any = None
    # A finite SET of acceptable terminal targets T_s (clause 4: P ⊆ T_s).
    terminal_target: FrozenSet[str] = field(default_factory=frozenset)
    evidence_ceiling: EvidenceCeiling = EvidenceCeiling.GRAMMAR_ONLY
    oracle_policy: Any = None
    allowed_transforms: FrozenSet[str] = field(default_factory=frozenset)


@dataclass(frozen=True)
class Packet:
    """Packet schema (spine §1.4): the primed fidelity fields of ``P = C(s)``."""

    family: str
    instance: str
    carrier: str
    constraints: FrozenSet[str] = field(default_factory=frozenset)
    protected_boundary: Any = None
    terminal_target: FrozenSet[str] = field(default_factory=frozenset)
    evidence_ceiling: EvidenceCeiling = EvidenceCeiling.GRAMMAR_ONLY
    oracle_policy: Any = None
    allowed_transforms: FrozenSet[str] = field(default_factory=frozenset)


def _refuse(clause: int, name: str, detail: str) -> Refusal:
    return Refusal(reason=f"fidelity_clause_{clause}_{name}", details=detail)


def fidelity(seed: Optional[Seed], packet: Packet) -> Result[Packet]:
    """Decide ``F(s, P)`` (spine §1.4); return ``packet`` or the first Refusal.

    Clauses are evaluated in spine order 1..7 and the first failure is returned,
    naming the failing clause. Mints no authority.
    """
    if seed is None:
        # Absence of a seed is NOT a fidelity pass -- there is simply no claim.
        return FIDELITY_NOT_CLAIMED  # type: ignore[return-value]

    # 1. Task identity preservation: family ∧ instance ∧ carrier equal.
    if seed.family != packet.family:
        return _refuse(
            1, "task_identity", f"family {seed.family!r} != {packet.family!r}"
        )
    if seed.instance != packet.instance:
        return _refuse(
            1, "task_identity", f"instance {seed.instance!r} != {packet.instance!r}"
        )
    if seed.carrier != packet.carrier:
        return _refuse(
            1, "task_identity", f"carrier {seed.carrier!r} != {packet.carrier!r}"
        )

    # 2. Constraint preservation: Norm(constraints) == Norm(constraints').
    if _norm_constraints(seed.constraints) != _norm_constraints(packet.constraints):
        dropped = _norm_constraints(seed.constraints) - _norm_constraints(
            packet.constraints
        )
        added = _norm_constraints(packet.constraints) - _norm_constraints(
            seed.constraints
        )
        return _refuse(
            2, "constraints", f"dropped={sorted(dropped)} added={sorted(added)}"
        )

    # 3. Protected boundary preservation: protected_boundary == protected_boundary'.
    if seed.protected_boundary != packet.protected_boundary:
        return _refuse(3, "protected_boundary", "protected boundary mutated")

    # 4. Terminal target preservation: terminal_target' ⊆ T_s.
    if not packet.terminal_target <= seed.terminal_target:
        extra = packet.terminal_target - seed.terminal_target
        return _refuse(4, "terminal_target", f"targets outside seed: {sorted(extra)}")

    # 5. Evidence ceiling preservation: e'_P ≤ e_s (no stronger evidence claim).
    if not allowed_evidence(packet.evidence_ceiling, seed.evidence_ceiling):
        return _refuse(
            5,
            "evidence_ceiling",
            f"packet {packet.evidence_ceiling.value} exceeds seed "
            f"{seed.evidence_ceiling.value}",
        )

    # 6. Oracle policy preservation: oracle_policy == oracle_policy'.
    if seed.oracle_policy != packet.oracle_policy:
        return _refuse(6, "oracle_policy", "oracle policy changed")

    # 7. Allowed transform preservation: allowed_transforms' ⊆ allowed_transforms.
    if not packet.allowed_transforms <= seed.allowed_transforms:
        extra = packet.allowed_transforms - seed.allowed_transforms
        return _refuse(
            7, "allowed_transforms", f"unlicensed transforms: {sorted(extra)}"
        )

    return packet

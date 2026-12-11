"""Role-scoped repair directives for a Local Green, Global Red interface defect.

When every module passes its own tests but the composed pipeline fails, parallel
workers that each see the whole receipt tend to "fix" the same seam from both sides
at once: the producer renames a key while the consumer renames its read to the old
name, and the next wave fails again. ``derive_role_directives`` breaks that symmetry
by dependency rank. The upstream producer of a contested seam holds its interface,
each consumer aligns to its producer, and a module with a conservation drift repairs
that drift. These are independent obligations recorded per seam: a module in the
middle of two contested seams aligns its input and holds its output in one directive. An immutable contract contradiction escalates every worker instead of
inviting a patch around an impossible specification.

Each worker receives one compact directive, not the raw receipt. Absorbed from the
retired ``concurrent_code_engineering_swarm`` experiment (arm C). Its evidence is one
seed (6102), where arm C closed in one wave and six calls against arm B's two waves
and twelve calls, so this is a design rule with a small witness, not a measured rate.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from enum import Enum


class DirectiveKind(str, Enum):
    """One obligation a worker can carry; a directive may carry several at once."""

    ALIGN_TO_UPSTREAM_SCHEMA = "ALIGN_TO_UPSTREAM_SCHEMA"
    HOLD_CANONICAL_INTERFACE = "HOLD_CANONICAL_INTERFACE"
    REPAIR_CONSERVATION = "REPAIR_CONSERVATION"
    NO_CHANGE = "NO_CHANGE"
    ESCALATE_INFEASIBLE = "ESCALATE_INFEASIBLE"


@dataclass(frozen=True)
class InterfaceSeam:
    """Keys one module produces and the keys its direct consumer reads from them."""

    producer: str
    consumer: str
    produced_keys: frozenset[str]
    read_keys: frozenset[str]

    @property
    def missing_keys(self) -> frozenset[str]:
        return self.read_keys - self.produced_keys

    @property
    def contested(self) -> bool:
        return bool(self.missing_keys)


@dataclass(frozen=True)
class ContractClash:
    """Two immutable contracts that no patch can satisfy together."""

    upstream: str
    downstream: str
    detail: str


@dataclass(frozen=True)
class InputAlignment:
    """Read only ``canonical_keys`` from ``producer``; ``missing_keys`` are the stale reads."""

    producer: str
    canonical_keys: tuple[str, ...]
    missing_keys: tuple[str, ...]

    def to_dict(self) -> dict[str, object]:
        return {
            "producer": self.producer,
            "canonical_keys": list(self.canonical_keys),
            "missing_keys": list(self.missing_keys),
        }


@dataclass(frozen=True)
class OutputHold:
    """Submit ``canonical_keys`` to ``consumer`` unchanged; that consumer aligns to them."""

    consumer: str
    canonical_keys: tuple[str, ...]

    def to_dict(self) -> dict[str, object]:
        return {"consumer": self.consumer, "canonical_keys": list(self.canonical_keys)}


@dataclass(frozen=True)
class RoleDirective:
    """One worker's compact directive: independent obligations, one record per seam.

    A worker can align inputs, hold outputs and repair conservation in the same wave;
    no obligation hides another. Records are sorted by counterpart module, so the
    order in which seams were supplied does not change the directive.
    """

    module: str
    rank: int
    align_inputs: tuple[InputAlignment, ...] = ()
    hold_outputs: tuple[OutputHold, ...] = ()
    repair_conservation: bool = False
    escalation: str = ""

    @property
    def obligations(self) -> tuple[DirectiveKind, ...]:
        if self.escalation:
            return (DirectiveKind.ESCALATE_INFEASIBLE,)
        found = []
        if self.align_inputs:
            found.append(DirectiveKind.ALIGN_TO_UPSTREAM_SCHEMA)
        if self.hold_outputs:
            found.append(DirectiveKind.HOLD_CANONICAL_INTERFACE)
        if self.repair_conservation:
            found.append(DirectiveKind.REPAIR_CONSERVATION)
        return tuple(found) or (DirectiveKind.NO_CHANGE,)

    def to_dict(self) -> dict[str, object]:
        return {
            "module": self.module,
            "rank": self.rank,
            "obligations": [kind.value for kind in self.obligations],
            "align_inputs": [record.to_dict() for record in self.align_inputs],
            "hold_outputs": [record.to_dict() for record in self.hold_outputs],
            "repair_conservation": self.repair_conservation,
            "escalation": self.escalation,
        }


def _ranks(module_order: Sequence[str]) -> dict[str, int]:
    ranks = {name: index for index, name in enumerate(module_order)}
    if not module_order or len(ranks) != len(module_order):
        raise ValueError("MODULE_ORDER_INVALID: name each module once, upstream first")
    return ranks


def _check_known(ranks: dict[str, int], names: Iterable[str], code: str) -> None:
    unknown = sorted(set(names) - ranks.keys())
    if unknown:
        raise ValueError(f"{code}: unknown modules {unknown}")


def derive_role_directives(
    module_order: Sequence[str],
    seams: Sequence[InterfaceSeam],
    conservation_drift: Iterable[str] = (),
    clashes: Sequence[ContractClash] = (),
) -> tuple[RoleDirective, ...]:
    """One directive per module, in dependency order.

    ``module_order`` lists modules upstream first; every seam must point downstream,
    and each producer-consumer pair is one seam. For every contested seam the
    consumer gets an ``InputAlignment`` naming that producer and its keys, and the
    producer gets an ``OutputHold`` naming that consumer. A module in
    ``conservation_drift`` also repairs conservation. These obligations are
    independent, so an intermediate module can align its input and hold its output.
    """
    ranks = _ranks(module_order)
    drift = frozenset(conservation_drift)
    _check_known(ranks, drift, "DRIFT_MODULE_UNKNOWN")
    pairs: set[tuple[str, str]] = set()
    for seam in seams:
        _check_known(ranks, (seam.producer, seam.consumer), "SEAM_MODULE_UNKNOWN")
        if ranks[seam.producer] >= ranks[seam.consumer]:
            raise ValueError(
                f"SEAM_ORDER_INVALID: {seam.producer} -> {seam.consumer} does not point downstream"
            )
        pair = (seam.producer, seam.consumer)
        if pair in pairs:
            raise ValueError(f"SEAM_DUPLICATE: {seam.producer} -> {seam.consumer} given twice")
        pairs.add(pair)
    for clash in clashes:
        _check_known(ranks, (clash.upstream, clash.downstream), "CLASH_MODULE_UNKNOWN")

    if clashes:
        detail = "; ".join(f"{c.upstream} vs {c.downstream}: {c.detail}" for c in clashes)
        return tuple(RoleDirective(name, ranks[name], escalation=detail) for name in module_order)

    contested = [seam for seam in seams if seam.contested]
    directives = []
    for name in module_order:
        align = sorted(
            (
                InputAlignment(
                    seam.producer, tuple(sorted(seam.produced_keys)), tuple(sorted(seam.missing_keys))
                )
                for seam in contested
                if seam.consumer == name
            ),
            key=lambda record: ranks[record.producer],
        )
        hold = sorted(
            (
                OutputHold(seam.consumer, tuple(sorted(seam.produced_keys)))
                for seam in contested
                if seam.producer == name
            ),
            key=lambda record: ranks[record.consumer],
        )
        directives.append(
            RoleDirective(name, ranks[name], tuple(align), tuple(hold), name in drift)
        )
    return tuple(directives)


__all__ = [
    "ContractClash",
    "DirectiveKind",
    "InputAlignment",
    "InterfaceSeam",
    "OutputHold",
    "RoleDirective",
    "derive_role_directives",
]

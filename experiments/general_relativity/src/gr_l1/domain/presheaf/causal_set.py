"""Finite causal-set poset carrier over exact rational event coordinates.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.presheaf.basic_matrix import coerce_exact_fraction
from gr_l1.domain.result import Err


@dataclass(frozen=True, slots=True)
class CausalEvent:
    """Labeled causal-set element with optional exact Fraction coordinate tuple."""

    label: int
    coords: tuple[int | Fraction, ...] = ()

    def __post_init__(self) -> None:
        if isinstance(self.label, bool) or not isinstance(self.label, int):
            raise TypeError(f"INVALID_LABEL: CausalEvent label must be int, got {self.label!r}")
        exact_coords: list[Fraction] = []
        for coord in self.coords:
            res = coerce_exact_fraction(coord)
            if isinstance(res, Err):
                if res.error.code == "FLOAT_FORBIDDEN":
                    raise TypeError(f"{res.error.code}: {res.error.message}")
                raise ValueError(f"{res.error.code}: {res.error.message}")
            exact_coords.append(res.value)
        object.__setattr__(self, "coords", tuple(exact_coords))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CausalEvent):
            return False
        return (self.label, self.coords) == (other.label, other.coords)

    def __hash__(self) -> int:
        return hash((CausalEvent, self.label, self.coords))


@dataclass(frozen=True, slots=True)
class CausalSet:
    """Immutable transitive-closed finite causal poset."""

    events: tuple[CausalEvent, ...]
    relations: tuple[tuple[int, int], ...]

    def __post_init__(self) -> None:
        sorted_events = tuple(sorted(self.events, key=lambda ev: ev.label))
        clean_rels: set[tuple[int, int]] = set()
        for pair in self.relations:
            if len(pair) != 2:
                raise ValueError(f"Causal relation must be a 2-tuple, got {pair!r}")
            src, dst = pair[0], pair[1]
            if (
                isinstance(src, bool)
                or isinstance(dst, bool)
                or not isinstance(src, int)
                or not isinstance(dst, int)
            ):
                raise TypeError("Causal relation labels must be exact int")
            clean_rels.add((src, dst))
        object.__setattr__(self, "events", sorted_events)
        object.__setattr__(self, "relations", tuple(sorted(clean_rels)))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CausalSet):
            return False
        return (self.events, self.relations) == (other.events, other.relations)

    def __hash__(self) -> int:
        return hash((CausalSet, self.events, self.relations))

    @property
    def size(self) -> int:
        return len(self.events)

    @property
    def relation(self) -> dict[int, frozenset[int]]:
        """Map each label to the frozenset of causal successors (including self)."""
        adj: dict[int, set[int]] = {ev.label: {ev.label} for ev in self.events}
        for src, dst in self.relations:
            adj.setdefault(src, {src}).add(dst)
        return {lbl: frozenset(succs) for lbl, succs in adj.items()}

    def precedes(self, a: CausalEvent, b: CausalEvent) -> bool:
        """Return True iff a <= b in the transitive causal partial order."""
        if a.label == b.label:
            return True
        return (a.label, b.label) in self.relations

    def strictly_precedes(self, a: CausalEvent, b: CausalEvent) -> bool:
        """Return True iff a < b strictly in the causal partial order."""
        return a.label != b.label and (a.label, b.label) in self.relations

    def causal_past_labels(self, event: CausalEvent) -> tuple[int, ...]:
        """Return sorted event labels in J^-(event) = {z : z <= event}."""
        return tuple(
            ev.label for ev in self.events if self.precedes(ev, event)
        )

    def covering_edges(self) -> tuple[tuple[CausalEvent, CausalEvent], ...]:
        """Return Hasse covering edges (a < b with no intermediate z)."""
        edges: list[tuple[CausalEvent, CausalEvent]] = []
        for a in self.events:
            for b in self.events:
                if not self.strictly_precedes(a, b):
                    continue
                is_cover = not any(
                    self.strictly_precedes(a, z) and self.strictly_precedes(z, b)
                    for z in self.events
                )
                if is_cover:
                    edges.append((a, b))
        return tuple(edges)

    @classmethod
    def from_relations(
        cls,
        events: Sequence[CausalEvent],
        pairs: Iterable[tuple[int, int]],
    ) -> CausalSet:
        """Construct a transitively closed CausalSet from generating order pairs."""
        labels = {ev.label for ev in events}
        edges: set[tuple[int, int]] = set()
        for src, dst in pairs:
            if src not in labels or dst not in labels:
                raise ValueError(f"Relation ({src}, {dst}) references unknown event")
            if src != dst:
                edges.add((src, dst))

        closure = set(edges)
        changed = True
        while changed:
            changed = False
            current = list(closure)
            for a, b in current:
                for c, d in current:
                    if b == c and a != d and (a, d) not in closure:
                        closure.add((a, d))
                        changed = True

        for a, b in closure:
            if (b, a) in closure:
                raise ValueError(f"Causal cycle detected between {a} and {b}")

        return cls(events=tuple(events), relations=tuple(sorted(closure)))


__all__ = ["CausalEvent", "CausalSet"]

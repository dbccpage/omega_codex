"""CompositionV3 Entity and Term Declaration in OEWAS V3.
=========================================================

Defines the CompositionV3 composition-term declaration.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple

from ..errors import DomainInvariantError
from ..value_objects.identifier import OperationId

ADMITTED_TERM_KINDS: frozenset[str] = frozenset({
    "unit",
    "primitive",
    "substitute",
    "composite",
    "sequence",
})


@dataclass(frozen=True, slots=True)
class CompositionV3:
    composition_id: str
    term_kind: str  # "unit", "primitive", "substitute", "composite", "sequence"
    root_operation_id: OperationId
    child_operation_ids: Tuple[OperationId, ...] = ()
    slot_bindings: Tuple[Tuple[int, OperationId], ...] = ()
    expected_boundary: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.composition_id, str) or isinstance(self.composition_id, bool):
            raise TypeError(f"composition_id must be a string, got {type(self.composition_id).__name__}")
        stripped_id = self.composition_id.strip()
        if not stripped_id:
            raise DomainInvariantError(
                code="INVALID_COMPOSITION_ID",
                message="composition_id must be a non-empty string",
                locus="CompositionV3.__post_init__",
            )
        object.__setattr__(self, "composition_id", stripped_id)

        if not isinstance(self.term_kind, str) or isinstance(self.term_kind, bool):
            raise TypeError(f"term_kind must be a string, got {type(self.term_kind).__name__}")
        normalized_kind = self.term_kind.strip().lower()
        if normalized_kind not in ADMITTED_TERM_KINDS:
            raise DomainInvariantError(
                code="UNADMITTED_TERM_KIND",
                message=f"term_kind {self.term_kind!r} is not in admitted kinds {sorted(ADMITTED_TERM_KINDS)}",
                locus="CompositionV3.__post_init__",
            )
        object.__setattr__(self, "term_kind", normalized_kind)

        if not isinstance(self.root_operation_id, OperationId):
            raise TypeError(
                f"root_operation_id must be OperationId, got {type(self.root_operation_id).__name__}"
            )

        # Defensively freeze child operation references
        children_tuple = tuple(self.child_operation_ids)
        for i, child in enumerate(children_tuple):
            if not isinstance(child, OperationId):
                raise TypeError(f"child_operation_ids[{i}] must be OperationId, got {type(child).__name__}")
        object.__setattr__(self, "child_operation_ids", children_tuple)

        # Defensively freeze slot bindings
        raw_bindings = tuple(self.slot_bindings)
        normalized_bindings: list[Tuple[int, OperationId]] = []
        for i, binding in enumerate(raw_bindings):
            if not isinstance(binding, (tuple, list)) or len(binding) != 2:
                raise TypeError(
                    f"slot_bindings[{i}] must be a 2-tuple (slot: int, op_id: OperationId), got {binding!r}"
                )
            slot, op = binding
            if isinstance(slot, bool) or not isinstance(slot, int) or slot < 0:
                raise DomainInvariantError(
                    code="INVALID_SLOT_INDEX",
                    message=f"slot_bindings[{i}][0] must be a non-negative integer slot index, got {slot!r}",
                    locus="CompositionV3.__post_init__",
                )
            if not isinstance(op, OperationId):
                raise TypeError(
                    f"slot_bindings[{i}][1] must be OperationId, got {type(op).__name__}"
                )
            normalized_bindings.append((slot, op))
        object.__setattr__(self, "slot_bindings", tuple(normalized_bindings))

        if not isinstance(self.expected_boundary, str):
            raise TypeError(f"expected_boundary must be a string, got {type(self.expected_boundary).__name__}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.composition_id == other.composition_id
            and self.term_kind == other.term_kind
            and self.root_operation_id == other.root_operation_id
            and self.child_operation_ids == other.child_operation_ids
            and self.slot_bindings == other.slot_bindings
            and self.expected_boundary == other.expected_boundary
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.composition_id,
            self.term_kind,
            self.root_operation_id,
            self.child_operation_ids,
            self.slot_bindings,
            self.expected_boundary,
        ))


# Semantic alias: CompositionTermDeclaration clarifies the declarative nature
CompositionTermDeclaration = CompositionV3

__all__ = [
    "ADMITTED_TERM_KINDS",
    "CompositionTermDeclaration",
    "CompositionV3",
]

"""Planar non-symmetric free multicategory."""

from __future__ import annotations

from typing import Any

from .multicategory_term import MulticategoryTerm


class FreeMulticategory:
    """Planar non-symmetric free multicategory over supplied generators."""

    def __init__(self, name: str = "OmegaResidualMulticategory") -> None:
        self.name = name
        self._operations: list[Any] = []

    def register_generator(self, pkg: Any) -> None:
        self._operations.append(pkg)

    @staticmethod
    def atomic_term(pkg: Any) -> MulticategoryTerm:
        return MulticategoryTerm(pkg, (pkg.residual_in,), pkg.residual_out)

    @staticmethod
    def substitute(
        parent: MulticategoryTerm, slot_index: int, child: MulticategoryTerm
    ) -> MulticategoryTerm:
        if slot_index < 0 or slot_index >= len(parent.inputs):
            raise IndexError(
                f"slot_index {slot_index} out of range for inputs of arity {len(parent.inputs)}"
            )
        expected = parent.inputs[slot_index]
        if child.output != expected:
            raise TypeError(
                f"Colour mismatch in planar substitution: expected child output {expected!r}, "
                f"got {child.output!r}"
            )

        def insert(term: MulticategoryTerm, index: int) -> MulticategoryTerm:
            assert term.slots is not None
            slots = list(term.slots)
            for position, slot in enumerate(slots):
                arity = len(slot.inputs) if isinstance(slot, MulticategoryTerm) else 1
                if index < arity:
                    slots[position] = insert(slot, index) if isinstance(slot, MulticategoryTerm) else child
                    break
                index -= arity
            else:
                raise AssertionError("free slot not found")
            inputs = tuple(
                colour
                for slot in slots
                for colour in (slot.inputs if isinstance(slot, MulticategoryTerm) else (slot,))
            )
            return MulticategoryTerm(term.op, inputs, term.output, tuple(slots))

        return insert(parent, slot_index)

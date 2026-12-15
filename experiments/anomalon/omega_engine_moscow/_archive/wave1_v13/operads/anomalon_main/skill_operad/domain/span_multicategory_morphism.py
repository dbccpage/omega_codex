from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from typing import Callable, Sequence
from .colours import ADMITTED_FINITE_COLOURS, Colour
from .errors import ArityMismatchError, DomainError, IllTypedCompositionError, InvalidColourError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .span_operands_support import _infer_colour_from_heading, partition_markdown_document
from .span_operand import SpanOperand


@dataclass(frozen=True)
class SpanMulticategoryMorphism:
    """An executable planar morphism operating on typed span operands."""

    name: str
    source_colours: tuple[str, ...]
    target_colour: str
    transform: Callable[[tuple[SpanOperand, ...]], Result[SpanOperand, DomainError]] = field(
        repr=False, compare=False
    )

    @property
    def arity(self) -> int:
        return len(self.source_colours)

    def execute(self, inputs: Sequence[SpanOperand]) -> Result[SpanOperand, DomainError]:
        """Execute the morphism on a sequence of span operands with strict sort checks."""
        if len(inputs) != self.arity:
            return Err(
                ArityMismatchError(
                    f"Morphism '{self.name}' expects arity {self.arity}, got {len(inputs)}"
                )
            )
        for i, (span, expected_colour) in enumerate(zip(inputs, self.source_colours)):
            if span.colour != expected_colour:
                return Err(
                    IllTypedCompositionError(
                        f"Slot {i} of '{self.name}' expects colour '{expected_colour}', got '{span.colour}' from {span.file_path}:{span.start_line}"
                    )
                )
        return self.transform(tuple(inputs))

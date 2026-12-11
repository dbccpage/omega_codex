from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple

from ..errors import AuthorityCeilingExceededError, DomainInvariantError
from ..value_objects.authority import AUTHORITY_RANK, AuthorityEffect
from ..value_objects.identifier import OperandId, OperationId
from ..value_objects.lifecycle_facets import SkillLifecycleV3
from ..value_objects.port_spec import PortSpecV3


@dataclass(frozen=True, slots=True)
class OperationV3:
    operation_id: OperationId
    inputs: Tuple[PortSpecV3, ...]
    output: PortSpecV3
    operand_refs: Tuple[OperandId, ...]
    lifecycle: SkillLifecycleV3
    residual_status: str
    effects: Tuple[str, ...] = ()
    tool_refs: Tuple[str, ...] = ()
    authority_effect: AuthorityEffect = AuthorityEffect.NONE
    authority_ceiling: AuthorityEffect = AuthorityEffect.NONE
    invocation_grade: str = "entry"
    description: str = ""
    replacement_operation_id: OperationId | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.operation_id, OperationId):
            raise TypeError(f"operation_id must be OperationId, got {type(self.operation_id).__name__}")

        # Defensively freeze collection inputs to tuples
        inputs_tuple = tuple(self.inputs)
        for i, inp in enumerate(inputs_tuple):
            if not isinstance(inp, PortSpecV3):
                raise TypeError(f"inputs[{i}] must be PortSpecV3, got {type(inp).__name__}")
        object.__setattr__(self, "inputs", inputs_tuple)

        if not isinstance(self.output, PortSpecV3):
            raise TypeError(f"output must be PortSpecV3, got {type(self.output).__name__}")

        operand_refs_tuple = tuple(self.operand_refs)
        for i, ref in enumerate(operand_refs_tuple):
            if not isinstance(ref, OperandId):
                raise TypeError(f"operand_refs[{i}] must be OperandId, got {type(ref).__name__}")
        object.__setattr__(self, "operand_refs", operand_refs_tuple)

        effects_tuple = tuple(self.effects)
        for i, eff in enumerate(effects_tuple):
            if not isinstance(eff, str) or isinstance(eff, bool) or not eff.strip():
                raise DomainInvariantError(
                    code="INVALID_OPERATION_EFFECT",
                    message=f"effects[{i}] must be a non-empty string",
                    locus="OperationV3.__post_init__",
                )
        object.__setattr__(self, "effects", effects_tuple)

        tool_refs_tuple = tuple(self.tool_refs)
        for i, tool in enumerate(tool_refs_tuple):
            if not isinstance(tool, str) or isinstance(tool, bool) or not tool.strip():
                raise DomainInvariantError(
                    code="INVALID_TOOL_REF",
                    message=f"tool_refs[{i}] must be a non-empty string",
                    locus="OperationV3.__post_init__",
                )
        object.__setattr__(self, "tool_refs", tool_refs_tuple)

        if not isinstance(self.lifecycle, SkillLifecycleV3):
            raise TypeError(f"lifecycle must be SkillLifecycleV3, got {type(self.lifecycle).__name__}")

        if not isinstance(self.residual_status, str) or isinstance(self.residual_status, bool):
            raise TypeError(f"residual_status must be a string, got {type(self.residual_status).__name__}")

        if not isinstance(self.description, str):
            raise TypeError(f"description must be a string, got {type(self.description).__name__}")

        if self.replacement_operation_id is not None and not isinstance(self.replacement_operation_id, OperationId):
            raise TypeError(
                f"replacement_operation_id must be OperationId, got {type(self.replacement_operation_id).__name__}"
            )

        if self.replacement_operation_id is not None and (
            self.lifecycle.admission.value != "Retired"
            or self.replacement_operation_id == self.operation_id
        ):
            raise DomainInvariantError(
                code="INVALID_REPLACEMENT_OPERATION",
                message="only a retired operation may name a distinct replacement",
                locus="OperationV3.__post_init__",
            )
        if AUTHORITY_RANK[self.authority_effect] > AUTHORITY_RANK[self.authority_ceiling]:
            raise AuthorityCeilingExceededError(
                code="AUTHORITY_CEILING_EXCEEDED",
                message=f"operation effect {self.authority_effect.value} exceeds ceiling {self.authority_ceiling.value}",
                locus="OperationV3.__post_init__",
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.operation_id == other.operation_id
            and self.inputs == other.inputs
            and (self.output == other.output)
            and (self.operand_refs == other.operand_refs)
            and (self.lifecycle == other.lifecycle)
            and (self.residual_status == other.residual_status)
            and (self.effects == other.effects)
            and (self.tool_refs == other.tool_refs)
            and (self.authority_effect == other.authority_effect)
            and (self.authority_ceiling == other.authority_ceiling)
            and (self.invocation_grade == other.invocation_grade)
            and (self.description == other.description)
            and (self.replacement_operation_id == other.replacement_operation_id)
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.operation_id,
            self.inputs,
            self.output,
            self.operand_refs,
            self.lifecycle,
            self.residual_status,
            self.effects,
            self.tool_refs,
            self.authority_effect,
            self.authority_ceiling,
            self.invocation_grade,
            self.description,
            self.replacement_operation_id,
        ))

    def to_operation_signature(self) -> any:
        """Project OperationV3 entity to its mathematical OperationSignature value object."""
        from ..operad.colours import Colour, ColourSignature
        from ..operad.operation import OperationId as OperadOperationId
        from ..operad.operation import OperationSignature

        source_colours = [Colour(inp.colour_id.value) for inp in self.inputs]
        target_colour = Colour(self.output.colour_id.value)

        # Convert explicitly to canonical OperadOperationId at this boundary
        op_id = OperadOperationId(self.operation_id.value)
        # If this operation represents an identity morphism, project it to canonical unit_for:
        if (
            self.residual_status == "identity"
            and len(source_colours) == 1
            and source_colours[0] == target_colour
            and (op_id.is_unit or op_id.value == target_colour.name)
        ):
            op_id = OperadOperationId.unit_for(target_colour)

        return OperationSignature(
            op_id=op_id,
            signature=ColourSignature(source=source_colours, target=target_colour),
            equivariant=False,
            residual_effect=self.residual_status,
        )


# Semantic alias: OperationDefinition clarifies the immutable declaration shape
OperationDefinition = OperationV3

__all__ = [
    "OperationDefinition",
    "OperationV3",
    "PortSpecV3",
]

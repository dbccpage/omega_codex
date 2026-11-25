"""Swarm wings and least-privilege AgentSlice capability confinement.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from .colours import Colour, Ok, Refusal, RefusalCode, Result
from .planar import OperadOp, PlanarTree, collect_ops, validate_tree


class SwarmWing(str, Enum):
    """Four canonical swarm wings from 008_oeop/levels/README.md."""

    TECHNE = "TECHNE"
    PANEPISTIMION = "PANEPISTIMION"
    OOUTWIRE = "OOUTWIRE"
    THANATOS = "THANATOS"

    @classmethod
    def parse(cls, raw: object) -> Result[SwarmWing]:
        if type(raw) is not str:
            return Refusal(
                code=RefusalCode.SLICE_VIOLATION,
                message=f"SwarmWing must be a str, got {type(raw).__name__}",
            )
        for member in cls:
            if member.value == raw:
                return Ok(member)
        return Refusal(
            code=RefusalCode.SLICE_VIOLATION,
            message=f"Unknown SwarmWing {raw!r}",
        )


@dataclass(frozen=True)
class AgentSlice:
    """Least-privilege capability partition confining an agent to licensed ops and colours."""

    agent_id: str
    wing: SwarmWing
    licensed_operations: frozenset[str]
    allowed_inputs: frozenset[Colour]
    allowed_outputs: frozenset[Colour]
    allow_identities: bool = True

    def __post_init__(self) -> None:
        if type(self.agent_id) is not str or not self.agent_id.strip():
            raise ValueError("agent_id must be a non-empty str")
        if not isinstance(self.wing, SwarmWing):
            raise TypeError("wing must be a SwarmWing")
        if type(self.allow_identities) is not bool:
            raise TypeError("allow_identities must be a bool")
        ops = frozenset(self.licensed_operations)
        for op_id in ops:
            if type(op_id) is not str or not op_id.strip():
                raise ValueError("Each licensed operation id must be a non-empty str")
        ins = frozenset(self.allowed_inputs)
        for col in ins:
            if not isinstance(col, Colour):
                raise TypeError("allowed_inputs must contain Colour values")
        outs = frozenset(self.allowed_outputs)
        for col in outs:
            if not isinstance(col, Colour):
                raise TypeError("allowed_outputs must contain Colour values")
        object.__setattr__(self, "licensed_operations", ops)
        object.__setattr__(self, "allowed_inputs", ins)
        object.__setattr__(self, "allowed_outputs", outs)

    def permits_op(self, op: OperadOp) -> Result[OperadOp]:
        """Check whether a single operation stays inside this capability slice."""
        if op.is_identity and self.allow_identities:
            if op.output not in self.allowed_inputs and op.output not in self.allowed_outputs:
                return Refusal(
                    code=RefusalCode.SLICE_VIOLATION,
                    message=(
                        f"Identity op {op.op_id!r} colour {op.output.value} is outside "
                        f"slice {self.agent_id!r}"
                    ),
                    detail={"agent_id": self.agent_id, "op_id": op.op_id},
                )
            return Ok(op)

        if op.op_id not in self.licensed_operations:
            return Refusal(
                code=RefusalCode.SLICE_VIOLATION,
                message=f"Op {op.op_id!r} is not licensed in slice {self.agent_id!r}",
                detail={"agent_id": self.agent_id, "op_id": op.op_id},
            )
        if op.capability_slice != self.wing.value:
            return Refusal(
                code=RefusalCode.SLICE_VIOLATION,
                message=(
                    f"Op {op.op_id!r} belongs to wing {op.capability_slice!r}, "
                    f"not slice wing {self.wing.value!r}"
                ),
                detail={
                    "agent_id": self.agent_id,
                    "expected_wing": self.wing.value,
                    "got_wing": op.capability_slice,
                    "op_id": op.op_id,
                },
            )
        for col in op.inputs:
            if col not in self.allowed_inputs:
                return Refusal(
                    code=RefusalCode.SLICE_VIOLATION,
                    message=(
                        f"Op {op.op_id!r} input colour {col.value} is outside "
                        f"slice {self.agent_id!r}"
                    ),
                    detail={"agent_id": self.agent_id, "colour": col.value, "op_id": op.op_id},
                )
        if op.output not in self.allowed_outputs:
            return Refusal(
                code=RefusalCode.SLICE_VIOLATION,
                message=(
                    f"Op {op.op_id!r} output colour {op.output.value} is outside "
                    f"slice {self.agent_id!r}"
                ),
                detail={"agent_id": self.agent_id, "colour": op.output.value, "op_id": op.op_id},
            )
        return Ok(op)


def verify_tree_confinement(tree: PlanarTree, agent_slice: AgentSlice) -> Result[PlanarTree]:
    """Verify every operation in a composed PlanarTree stays inside `agent_slice`."""
    checked = validate_tree(tree)
    if checked.is_refusal:
        return checked
    for op in collect_ops(tree):
        perm = agent_slice.permits_op(op)
        if perm.is_refusal:
            return perm
    return Ok(tree)

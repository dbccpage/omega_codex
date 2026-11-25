"""Planar coloured operad operations, inductive trees, partial composition, and evaluation.

Fixes legacy defects from 008_oeop/atlas/12:
- Structural is_identity flag validated against inputs == (c,) and output == c
  (never inferred from 'id_*' op_id prefix).
- Genuine inductive tree grafting compose_at(tree, leaf_index, subtree) satisfying
  left/right unit laws (under normalise) and sequential/parallel associativity.
- Content-addressed tree_digest avoiding composite ID collisions.
- Post-order value evaluation consuming ordered leaf values without 1-tuple unpacking
  or double residual/cost accumulation.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Any, Callable, Mapping, Sequence

from .colours import (
    AUTHORITY_EFFECT_NONE,
    Colour,
    Ok,
    Polarity,
    Refusal,
    RefusalCode,
    ResidualEffect,
    Result,
    Terms,
    canonical_json,
)


MAX_OP_COST: int = (1 << 63) - 1


@dataclass(frozen=True)
class OperadOp:
    """Typed multi-input planar operad operation."""

    op_id: str
    inputs: tuple[Colour, ...]
    output: Colour
    polarity: Polarity = Polarity.PLUS
    residual_effect: ResidualEffect = ResidualEffect.UNKNOWN
    capability_slice: str = "TECHNE"
    terms: Terms = Terms()
    is_identity: bool = False
    cost: int = 1

    def __post_init__(self) -> None:
        if type(self.op_id) is not str or not self.op_id.strip():
            raise ValueError("op_id must be a non-empty str")
        if not isinstance(self.output, Colour):
            raise TypeError("output must be a Colour")
        if not isinstance(self.polarity, Polarity):
            raise TypeError("polarity must be a Polarity")
        if not isinstance(self.residual_effect, ResidualEffect):
            raise TypeError("residual_effect must be a ResidualEffect")
        if type(self.capability_slice) is not str or not self.capability_slice.strip():
            raise ValueError("capability_slice must be a non-empty str")
        if not isinstance(self.terms, Terms):
            raise TypeError("terms must be a Terms value object")
        if type(self.is_identity) is not bool:
            raise TypeError("is_identity must be a bool")
        if type(self.cost) is not int or self.cost < 0 or self.cost > MAX_OP_COST:
            raise ValueError(f"cost must be an int in 0..={MAX_OP_COST}")
        inputs_tuple = tuple(self.inputs)
        for col in inputs_tuple:
            if not isinstance(col, Colour):
                raise TypeError(f"Each input must be a Colour, got {type(col).__name__}")
        object.__setattr__(self, "inputs", inputs_tuple)
        if self.is_identity:
            if inputs_tuple != (self.output,):
                raise ValueError(
                    f"Identity op {self.op_id!r} must have inputs == (output,), "
                    f"got {inputs_tuple!r} -> {self.output!r}"
                )
            if self.polarity is not Polarity.PLUS:
                raise ValueError("Identity op must have polarity PLUS")
            if self.residual_effect is not ResidualEffect.NEUTRAL:
                raise ValueError("Identity op must have residual_effect NEUTRAL")
            if self.cost != 0:
                raise ValueError("Identity op must have cost == 0")

    @property
    def arity(self) -> int:
        return len(self.inputs)

    def to_dict(self) -> dict[str, Any]:
        return {
            "capability_slice": self.capability_slice,
            "cost": self.cost,
            "inputs": [c.value for c in self.inputs],
            "is_identity": self.is_identity,
            "op_id": self.op_id,
            "output": self.output.value,
            "polarity": self.polarity.value,
            "residual_effect": self.residual_effect.value,
            "terms": self.terms.to_dict(),
        }


def identity_op(colour: Colour, capability_slice: str = "TECHNE") -> OperadOp:
    """Construct the structural identity operation id_c : (c) -> c."""
    if not isinstance(colour, Colour):
        raise TypeError("colour must be a Colour")
    return OperadOp(
        op_id=f"id_{colour.value}",
        inputs=(colour,),
        output=colour,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.NEUTRAL,
        capability_slice=capability_slice,
        terms=Terms(holds_on=("structural_identity",)),
        is_identity=True,
        cost=0,
    )


@dataclass(frozen=True)
class Leaf:
    """Open typed input leaf of a planar operad tree."""

    colour: Colour

    def __post_init__(self) -> None:
        if not isinstance(self.colour, Colour):
            raise TypeError("Leaf.colour must be a Colour")

    @property
    def output(self) -> Colour:
        return self.colour

    @property
    def leaf_colours(self) -> tuple[Colour, ...]:
        return (self.colour,)

    @property
    def arity(self) -> int:
        return 1

    @property
    def node_count(self) -> int:
        return 0

    @property
    def non_identity_op_count(self) -> int:
        return 0

    @property
    def total_cost(self) -> int:
        return 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "colour": self.colour.value,
            "kind": "leaf",
        }


@dataclass(frozen=True)
class Node:
    """Internal operation application node with ordered child subtrees."""

    op: OperadOp
    children: tuple[PlanarTree, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.op, OperadOp):
            raise TypeError("Node.op must be an OperadOp")
        children_tuple = tuple(self.children)
        for child in children_tuple:
            if not isinstance(child, (Leaf, Node)):
                raise TypeError("Node children must be Leaf or Node")
        object.__setattr__(self, "children", children_tuple)

    @property
    def output(self) -> Colour:
        return self.op.output

    @property
    def leaf_colours(self) -> tuple[Colour, ...]:
        acc: list[Colour] = []
        for child in self.children:
            acc.extend(child.leaf_colours)
        return tuple(acc)

    @property
    def arity(self) -> int:
        return len(self.leaf_colours)

    @property
    def node_count(self) -> int:
        return 1 + sum(child.node_count for child in self.children)

    @property
    def non_identity_op_count(self) -> int:
        own = 0 if self.op.is_identity else 1
        return own + sum(child.non_identity_op_count for child in self.children)

    @property
    def total_cost(self) -> int:
        total = self.op.cost + sum(child.total_cost for child in self.children)
        if total > MAX_OP_COST:
            raise OverflowError(
                f"Tree total_cost {total} exceeds MAX_OP_COST ({MAX_OP_COST}); "
                "use checked_total_cost()"
            )
        return total

    def to_dict(self) -> dict[str, Any]:
        return {
            "children": [child.to_dict() for child in self.children],
            "inputs": [c.value for c in self.op.inputs],
            "is_identity": self.op.is_identity,
            "kind": "node",
            "op_id": self.op.op_id,
            "output": self.op.output.value,
        }


PlanarTree = Leaf | Node


def corolla(op: OperadOp) -> Node:
    """Build the 1-node corolla Node(op, (Leaf(c_0), ..., Leaf(c_{n-1})))."""
    return Node(op=op, children=tuple(Leaf(c) for c in op.inputs))


def collect_ops(tree: PlanarTree) -> tuple[OperadOp, ...]:
    """Return all operations in pre-order traversal."""
    if isinstance(tree, Leaf):
        return ()
    ops: list[OperadOp] = [tree.op]
    for child in tree.children:
        ops.extend(collect_ops(child))
    return tuple(ops)


def validate_tree(tree: PlanarTree) -> Result[PlanarTree]:
    """Verify arity, slot colours, and identity structural invariants across the full tree."""
    if isinstance(tree, Leaf):
        if not isinstance(tree.colour, Colour):
            return Refusal(RefusalCode.INVALID_COLOUR, "Leaf colour is not a canonical Colour")
        return Ok(tree)
    if not isinstance(tree, Node):
        return Refusal(RefusalCode.COLOUR_MISMATCH, "Tree must be Leaf or Node")

    op = tree.op
    if type(op.cost) is not int or op.cost < 0 or op.cost > MAX_OP_COST:
        return Refusal(
            RefusalCode.INVALID_RATIONAL,
            f"Op {op.op_id!r} cost exceeds representable domain 0..={MAX_OP_COST}",
        )
    if op.is_identity:
        if (
            op.inputs != (op.output,)
            or op.polarity is not Polarity.PLUS
            or op.residual_effect is not ResidualEffect.NEUTRAL
            or op.cost != 0
        ):
            return Refusal(
                RefusalCode.INVALID_IDENTITY,
                f"Identity op {op.op_id!r} violates structural identity signature",
            )

    if len(tree.children) != len(op.inputs):
        return Refusal(
            code=RefusalCode.ARITY_MISMATCH,
            message=(
                f"Op {op.op_id!r} expects {len(op.inputs)} children, got {len(tree.children)}"
            ),
            detail={
                "expected": len(op.inputs),
                "got": len(tree.children),
                "op_id": op.op_id,
            },
        )

    for idx, (expected_colour, child) in enumerate(zip(op.inputs, tree.children)):
        child_res = validate_tree(child)
        if child_res.is_refusal:
            return child_res
        if child.output != expected_colour:
            return Refusal(
                code=RefusalCode.COLOUR_MISMATCH,
                message=(
                    f"Op {op.op_id!r} slot {idx} expects {expected_colour.value}, "
                    f"got {child.output.value}"
                ),
                detail={
                    "expected": expected_colour.value,
                    "got": child.output.value,
                    "op_id": op.op_id,
                    "slot": idx,
                },
            )
    return Ok(tree)


def _graft_at(tree: PlanarTree, leaf_index: int, subtree: PlanarTree) -> PlanarTree:
    """Internal unchecked graft once bounds and colours are validated."""
    if isinstance(tree, Leaf):
        if leaf_index != 0:
            raise IndexError("Internal graft index invariant violated")
        return subtree

    offset = 0
    new_children: list[PlanarTree] = []
    for child in tree.children:
        child_arity = child.arity
        if offset <= leaf_index < offset + child_arity:
            new_children.append(_graft_at(child, leaf_index - offset, subtree))
        else:
            new_children.append(child)
        offset += child_arity
    return Node(op=tree.op, children=tuple(new_children))


def compose_at(outer: PlanarTree, leaf_index: int, inner: PlanarTree) -> Result[PlanarTree]:
    """Checked planar partial composition (outer o_{leaf_index} inner) on open leaves.

    Substitutes `inner` into the 0-based `leaf_index`-th open leaf of `outer`.
    Refuses fail-closed on invalid trees, non-int/out-of-bounds leaf_index, or colour mismatch.
    """
    outer_check = validate_tree(outer)
    if outer_check.is_refusal:
        return outer_check
    inner_check = validate_tree(inner)
    if inner_check.is_refusal:
        return inner_check

    if type(leaf_index) is not int:
        return Refusal(
            code=RefusalCode.SLOT_OUT_OF_RANGE,
            message=f"leaf_index must be an int, got {type(leaf_index).__name__}",
        )

    leaves = outer.leaf_colours
    if leaf_index < 0 or leaf_index >= len(leaves):
        return Refusal(
            code=RefusalCode.SLOT_OUT_OF_RANGE,
            message=f"leaf_index {leaf_index} out of bounds for arity {len(leaves)}",
            detail={"arity": len(leaves), "leaf_index": leaf_index},
        )

    expected = leaves[leaf_index]
    if inner.output != expected:
        return Refusal(
            code=RefusalCode.COLOUR_MISMATCH,
            message=(
                f"Cannot graft inner output {inner.output.value} into leaf {leaf_index} "
                f"expecting {expected.value}"
            ),
            detail={
                "expected": expected.value,
                "got": inner.output.value,
                "leaf_index": leaf_index,
            },
        )

    grafted = _graft_at(outer, leaf_index, inner)
    return validate_tree(grafted)


def normalise_tree(tree: PlanarTree) -> Result[PlanarTree]:
    """Eliminate structural identity nodes (where op.is_identity is True) cleanly."""
    checked = validate_tree(tree)
    if checked.is_refusal:
        return checked
    return Ok(_normalise_checked(tree))


def _normalise_checked(tree: PlanarTree) -> PlanarTree:
    if isinstance(tree, Leaf):
        return tree
    norm_children = tuple(_normalise_checked(c) for c in tree.children)
    if tree.op.is_identity:
        return norm_children[0]
    return Node(op=tree.op, children=norm_children)


def tree_canonical_json(tree: PlanarTree) -> str:
    """Canonical sorted-key compact JSON representation of a PlanarTree."""
    return canonical_json(tree.to_dict())


def tree_digest(tree: PlanarTree) -> str:
    """Content-addressed SHA-256 hex digest over the full canonical tree structure."""
    return hashlib.sha256(tree_canonical_json(tree).encode("utf-8")).hexdigest()


ExecutorFn = Callable[[tuple[Any, ...]], Any]


@dataclass(frozen=True)
class EvaluationOutcome:
    """Result of concrete post-order evaluation of a PlanarTree."""

    value: Any
    total_cost: int
    executed_ops: tuple[str, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE


def checked_total_cost(tree: PlanarTree) -> Result[int]:
    """Sum operation costs across a tree within 0..=MAX_OP_COST, failing closed on overflow."""
    if isinstance(tree, Leaf):
        return Ok(0)
    if not isinstance(tree, Node):
        return Refusal(RefusalCode.COLOUR_MISMATCH, "Tree must be Leaf or Node")
    if type(tree.op.cost) is not int or tree.op.cost < 0 or tree.op.cost > MAX_OP_COST:
        return Refusal(
            RefusalCode.INVALID_RATIONAL,
            f"Op {tree.op.op_id!r} cost exceeds representable domain 0..={MAX_OP_COST}",
        )
    acc = tree.op.cost
    for child in tree.children:
        child_res = checked_total_cost(child)
        if child_res.is_refusal:
            return child_res
        acc += child_res.value
        if acc > MAX_OP_COST:
            return Refusal(
                RefusalCode.INVALID_RATIONAL,
                f"Tree total_cost exceeds representable domain 0..={MAX_OP_COST}",
            )
    return Ok(acc)


def evaluate_tree(
    tree: PlanarTree,
    leaf_values: Sequence[Any],
    executors: Mapping[str, ExecutorFn],
) -> Result[EvaluationOutcome]:
    """Evaluate a validated PlanarTree on an ordered sequence of leaf values.

    - Repeated colours receive distinct positional values from `leaf_values`.
    - Tuple-valued leaf inputs or intermediate outputs remain atomic (never unpacked).
    - Structural identity ops return their single argument untouched with 0 cost.
    - Executor exceptions are caught and converted into typed EXECUTOR_FAILED refusals.
    """
    checked = validate_tree(tree)
    if checked.is_refusal:
        return checked
    cost_check = checked_total_cost(tree)
    if cost_check.is_refusal:
        return cost_check

    expected_arity = tree.arity
    if len(leaf_values) != expected_arity:
        return Refusal(
            code=RefusalCode.ARITY_MISMATCH,
            message=f"Expected {expected_arity} ordered leaf values, got {len(leaf_values)}",
            detail={"expected": expected_arity, "got": len(leaf_values)},
        )

    cursor = [0]
    executed: list[str] = []
    cost_acc = [0]

    def _eval(node: PlanarTree) -> Result[Any]:
        if isinstance(node, Leaf):
            val = leaf_values[cursor[0]]
            cursor[0] += 1
            return Ok(val)

        child_vals: list[Any] = []
        for child in node.children:
            res = _eval(child)
            if res.is_refusal:
                return res
            child_vals.append(res.value)

        if node.op.is_identity:
            executed.append(node.op.op_id)
            return Ok(child_vals[0])

        fn = executors.get(node.op.op_id)
        if fn is None:
            return Refusal(
                code=RefusalCode.EXECUTOR_FAILED,
                message=f"Missing executor for op {node.op.op_id!r}",
                detail={"op_id": node.op.op_id},
            )
        try:
            out_val = fn(tuple(child_vals))
        except Exception as exc:
            return Refusal(
                code=RefusalCode.EXECUTOR_FAILED,
                message=f"Executor for {node.op.op_id!r} raised {type(exc).__name__}: {exc}",
                detail={"exception": type(exc).__name__, "op_id": node.op.op_id},
            )
        executed.append(node.op.op_id)
        cost_acc[0] += node.op.cost
        return Ok(out_val)

    final = _eval(tree)
    if final.is_refusal:
        return final
    return Ok(
        EvaluationOutcome(
            value=final.value,
            total_cost=cost_acc[0],
            executed_ops=tuple(executed),
            authority_effect=AUTHORITY_EFFECT_NONE,
        )
    )

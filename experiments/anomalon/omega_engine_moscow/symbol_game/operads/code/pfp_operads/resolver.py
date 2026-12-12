"""Deterministic planar OpResolver with identity support and fail-closed polarized gating.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from .colours import (
    AUTHORITY_EFFECT_NONE,
    Colour,
    Ok,
    Refusal,
    RefusalCode,
    Result,
)
from .planar import (
    Leaf,
    Node,
    OperadOp,
    PlanarTree,
    checked_total_cost,
    identity_op,
    tree_canonical_json,
    tree_digest,
    validate_tree,
)
from .polarized import DetectorFn, PolarizedOperad
from .slices import AgentSlice

MAX_INPUTS: int = 128
MAX_OPS_HARD_LIMIT: int = 8


def is_ordered_subsequence(leaves: Sequence[Colour], inputs: Sequence[Colour]) -> bool:
    """Return True iff `leaves` appears as an ordered subsequence of `inputs`."""
    it = iter(inputs)
    return all(any(inp == leaf for inp in it) for leaf in leaves)


@dataclass(frozen=True)
class ResolutionResult:
    """Deterministic shortest-tree planar resolution outcome."""

    tree: PlanarTree
    non_identity_ops: int
    total_cost: int
    tree_canonical: str
    tree_sha256: str
    used_leaves: tuple[Colour, ...]
    cleared_anti_ops: tuple[str, ...] = ()
    authority_effect: str = AUTHORITY_EFFECT_NONE


class OpResolver:
    """Bounded deterministic shortest-tree planar operad resolver."""

    def __init__(self, operad: PolarizedOperad) -> None:
        if not isinstance(operad, PolarizedOperad):
            raise TypeError("operad must be a PolarizedOperad")
        self.operad = operad

    def resolve(
        self,
        inputs: Sequence[Colour],
        goal: Colour,
        *,
        max_ops: int = 4,
        agent_slice: AgentSlice | None = None,
        detectors: Mapping[str, DetectorFn] | None = None,
        subject: Any = None,
        downgraded_anti_ops: frozenset[str] = frozenset(),
    ) -> Result[ResolutionResult]:
        """Resolve the shortest valid planar tree from ordered `inputs` to `goal`."""
        if not isinstance(goal, Colour):
            return Refusal(
                code=RefusalCode.INVALID_COLOUR,
                message=f"goal must be a canonical Colour, got {type(goal).__name__}",
            )
        if type(max_ops) is not int or max_ops < 0 or max_ops > MAX_OPS_HARD_LIMIT:
            return Refusal(
                code=RefusalCode.COMPOSITION_LIMIT,
                message=f"max_ops must be an int in 0..={MAX_OPS_HARD_LIMIT}, got {max_ops!r}",
            )

        input_list = tuple(inputs)
        if len(input_list) > MAX_INPUTS:
            return Refusal(
                code=RefusalCode.COMPOSITION_LIMIT,
                message=f"Input count {len(input_list)} exceeds limit {MAX_INPUTS}",
            )
        for col in input_list:
            if not isinstance(col, Colour):
                return Refusal(
                    code=RefusalCode.INVALID_COLOUR,
                    message=f"All inputs must be canonical Colour, got {type(col).__name__}",
                )

        # Direct identity resolution c -> c (fixes legacy NO_ADMISSIBLE_PATH bug).
        if goal in input_list:
            wing_name = agent_slice.wing.value if agent_slice is not None else "TECHNE"
            id_tree: PlanarTree = Node(op=identity_op(goal, capability_slice=wing_name), children=(Leaf(goal),))
            if agent_slice is None or agent_slice.permits_op(id_tree.op).is_ok:
                return self._finalize(
                    id_tree,
                    detectors=detectors,
                    subject=subject,
                    downgraded_anti_ops=downgraded_anti_ops,
                )

        all_ops = tuple(op for op in self.operad.constructive_ops if not op.is_identity)
        if agent_slice is not None:
            permitted_ops = tuple(op for op in all_ops if agent_slice.permits_op(op).is_ok)
        else:
            permitted_ops = all_ops

        best = self._search_best(permitted_ops, input_list, goal, max_ops)
        if best is None:
            if agent_slice is not None:
                unrestricted = self._search_best(all_ops, input_list, goal, max_ops)
                if unrestricted is not None:
                    return Refusal(
                        code=RefusalCode.SLICE_VIOLATION,
                        message=(
                            f"Path to {goal.value} exists in operad but violates "
                            f"AgentSlice {agent_slice.agent_id!r}"
                        ),
                        detail={"agent_id": agent_slice.agent_id, "goal": goal.value},
                    )
            return Refusal(
                code=RefusalCode.NO_ADMISSIBLE_PATH,
                message=(
                    f"No planar composition from {[c.value for c in input_list]} "
                    f"to {goal.value} within max_ops={max_ops}"
                ),
                detail={
                    "goal": goal.value,
                    "inputs": [c.value for c in input_list],
                    "max_ops": max_ops,
                },
            )

        return self._finalize(
            best,
            detectors=detectors,
            subject=subject,
            downgraded_anti_ops=downgraded_anti_ops,
        )

    def _finalize(
        self,
        tree: PlanarTree,
        *,
        detectors: Mapping[str, DetectorFn] | None,
        subject: Any,
        downgraded_anti_ops: frozenset[str],
    ) -> Result[ResolutionResult]:
        checked = validate_tree(tree)
        if checked.is_refusal:
            return checked
        cost_check = checked_total_cost(tree)
        if cost_check.is_refusal:
            return cost_check

        cleared: tuple[str, ...] = ()
        if detectors is not None:
            screen = self.operad.screen_tree(
                tree,
                detectors,
                subject,
                downgraded_anti_ops=downgraded_anti_ops,
            )
            if screen.is_refusal:
                return screen
            cleared = screen.value.cleared_anti_ops

        canonical = tree_canonical_json(tree)
        return Ok(
            ResolutionResult(
                tree=tree,
                non_identity_ops=tree.non_identity_op_count,
                total_cost=cost_check.value,
                tree_canonical=canonical,
                tree_sha256=tree_digest(tree),
                used_leaves=tree.leaf_colours,
                cleared_anti_ops=cleared,
                authority_effect=AUTHORITY_EFFECT_NONE,
            )
        )

    def _search_best(
        self,
        ops: tuple[OperadOp, ...],
        inputs: tuple[Colour, ...],
        goal: Colour,
        max_ops: int,
    ) -> PlanarTree | None:
        by_output: dict[Colour, list[OperadOp]] = {}
        for op in ops:
            by_output.setdefault(op.output, []).append(op)
        for col_ops in by_output.values():
            col_ops.sort(key=lambda o: o.op_id)

        avail_root: Counter[Colour] = Counter(inputs)
        candidates: list[PlanarTree] = []

        def _enum_for_colour(
            target: Colour,
            budget: int,
            avail: Counter[Colour],
            active_ops: frozenset[str],
            allow_leaf: bool,
        ) -> list[tuple[PlanarTree, int, Counter[Colour]]]:
            out: list[tuple[PlanarTree, int, Counter[Colour]]] = []
            if allow_leaf and avail[target] > 0:
                next_avail = Counter(avail)
                next_avail[target] -= 1
                out.append((Leaf(target), 0, next_avail))

            if budget <= 0:
                return out

            for op in by_output.get(target, ()):
                if op.op_id in active_ops:
                    continue
                next_active = active_ops | {op.op_id}
                child_bundles = _fill_slots(op.inputs, 0, budget - 1, avail, next_active)
                for children, used_ops, rem_avail in child_bundles:
                    out.append((Node(op=op, children=children), 1 + used_ops, rem_avail))
            return out

        def _fill_slots(
            slot_colours: tuple[Colour, ...],
            idx: int,
            budget: int,
            avail: Counter[Colour],
            active_ops: frozenset[str],
        ) -> list[tuple[tuple[PlanarTree, ...], int, Counter[Colour]]]:
            if idx == len(slot_colours):
                return [((), 0, avail)]
            slot_col = slot_colours[idx]
            results: list[tuple[tuple[PlanarTree, ...], int, Counter[Colour]]] = []
            for sub_tree, sub_ops, rem_after_sub in _enum_for_colour(
                slot_col, budget, avail, active_ops, allow_leaf=True
            ):
                tail_bundles = _fill_slots(
                    slot_colours, idx + 1, budget - sub_ops, rem_after_sub, active_ops
                )
                for tail_children, tail_ops, rem_after_tail in tail_bundles:
                    results.append(
                        ((sub_tree,) + tail_children, sub_ops + tail_ops, rem_after_tail)
                    )
            return results

        # Top-level search requires at least 1 op (identity c -> c is handled explicitly above).
        for tree, _, _ in _enum_for_colour(goal, max_ops, avail_root, frozenset(), allow_leaf=False):
            if is_ordered_subsequence(tree.leaf_colours, inputs):
                candidates.append(tree)

        if not candidates:
            return None

        candidates.sort(key=lambda t: (t.non_identity_op_count, tree_canonical_json(t)))
        return candidates[0]

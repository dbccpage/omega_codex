"""Polarized operad (O^+, O^-), anti-op detectors, fail-closed gating, and exact somatic decay.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
from typing import Any, Callable, Mapping

from .colours import (
    AUTHORITY_EFFECT_NONE,
    Colour,
    Ok,
    Polarity,
    Refusal,
    RefusalCode,
    Result,
    canonical_json,
    format_fraction,
    require_fraction,
)
from .planar import OperadOp, PlanarTree, collect_ops, validate_tree


class GraftSite(str, Enum):
    """Three canonical anti-skill grafting sites (008_oeop/atlas/13)."""

    VERTEX = "VERTEX"
    EDGE = "EDGE"
    TREE = "TREE"


@dataclass(frozen=True)
class SomaticWeight:
    """Exact rational somatic weight with deterministic rational decay (zero floats)."""

    weight: Fraction
    decay_num: int = 1
    decay_den: int = 2

    def __post_init__(self) -> None:
        w_res = require_fraction(self.weight, "weight", allow_negative=False)
        if w_res.is_refusal:
            raise ValueError(w_res.message)
        if type(self.decay_num) is not int or type(self.decay_den) is not int:
            raise TypeError("decay_num and decay_den must be exact int")
        if self.decay_den <= 0 or self.decay_num <= 0 or self.decay_num > self.decay_den:
            raise ValueError(
                f"Decay factor must satisfy 0 < decay_num <= decay_den, "
                f"got {self.decay_num}/{self.decay_den}"
            )
        object.__setattr__(self, "weight", w_res.value)

    def decay(self, steps: int = 1) -> Result[SomaticWeight]:
        """Apply exact rational decay w' = w * (decay_num / decay_den)^steps."""
        if type(steps) is not int or steps < 0:
            return Refusal(
                code=RefusalCode.INVALID_RATIONAL,
                message=f"decay steps must be a non-negative int, got {steps!r}",
            )
        factor = Fraction(self.decay_num, self.decay_den) ** steps
        return Ok(
            SomaticWeight(
                weight=self.weight * factor,
                decay_num=self.decay_num,
                decay_den=self.decay_den,
            )
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "decay_den": self.decay_den,
            "decay_num": self.decay_num,
            "weight": format_fraction(self.weight),
        }


@dataclass(frozen=True)
class AntiOpGuard:
    """Interrogative anti-op (O^-) attached to a specific constructive op slot or graft site."""

    anti_op_id: str
    target_op_id: str
    slot: int
    inspects: Colour
    refusal_code: RefusalCode = RefusalCode.POLARITY_BLOCKED
    graft_site: GraftSite = GraftSite.VERTEX
    somatic_weight: SomaticWeight = SomaticWeight(weight=Fraction(1, 1))
    summary: str = ""

    def __post_init__(self) -> None:
        if type(self.anti_op_id) is not str or not self.anti_op_id.strip():
            raise ValueError("anti_op_id must be a non-empty str")
        if type(self.target_op_id) is not str or not self.target_op_id.strip():
            raise ValueError("target_op_id must be a non-empty str")
        if type(self.slot) is not int or self.slot < 0:
            raise ValueError("slot must be a non-negative int")
        if not isinstance(self.inspects, Colour):
            raise TypeError("inspects must be a Colour")
        if not isinstance(self.refusal_code, RefusalCode):
            raise TypeError("refusal_code must be a RefusalCode")
        if not isinstance(self.graft_site, GraftSite):
            raise TypeError("graft_site must be a GraftSite")
        if not isinstance(self.somatic_weight, SomaticWeight):
            raise TypeError("somatic_weight must be a SomaticWeight")


DetectorFn = Callable[[Any], bool]
OpDetectorFn = Callable[[OperadOp], bool]


@dataclass(frozen=True)
class ScreeningOutcome:
    """Record of anti-op screening when no guard fires (all guards cleared)."""

    cleared_anti_ops: tuple[str, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE


class PolarizedOperad:
    """Polarized operad (O^+, O^-) with preflight guard-slot validation and fail-closed gating."""

    def __init__(
        self,
        constructive_ops: tuple[OperadOp, ...] = (),
        anti_ops: tuple[AntiOpGuard, ...] = (),
    ) -> None:
        self._ops: dict[str, OperadOp] = {}
        self._anti_ops: dict[str, AntiOpGuard] = {}
        for op in constructive_ops:
            res = self.register_op(op)
            if res.is_refusal:
                raise ValueError(f"{res.code.value}: {res.message}")
        for guard in anti_ops:
            res = self.register_anti_op(guard)
            if res.is_refusal:
                raise ValueError(f"{res.code.value}: {res.message}")

    def register_op(self, op: OperadOp) -> Result[OperadOp]:
        if op.polarity is not Polarity.PLUS:
            return Refusal(
                code=RefusalCode.POLARITY_BLOCKED,
                message=f"Constructive registry O^+ refuses non-PLUS op {op.op_id!r}",
            )
        if op.op_id in self._ops or op.op_id in self._anti_ops:
            return Refusal(
                code=RefusalCode.DUPLICATE_OPERATION,
                message=f"Duplicate operation id {op.op_id!r}",
            )
        self._ops[op.op_id] = op
        return Ok(op)

    def register_anti_op(self, guard: AntiOpGuard) -> Result[AntiOpGuard]:
        if guard.anti_op_id in self._anti_ops or guard.anti_op_id in self._ops:
            return Refusal(
                code=RefusalCode.DUPLICATE_OPERATION,
                message=f"Duplicate anti-op id {guard.anti_op_id!r}",
            )
        target = self._ops.get(guard.target_op_id)
        if target is None:
            return Refusal(
                code=RefusalCode.GUARD_SLOT_INVALID,
                message=f"Anti-op {guard.anti_op_id!r} targets unknown op {guard.target_op_id!r}",
            )
        if guard.slot >= len(target.inputs):
            return Refusal(
                code=RefusalCode.GUARD_SLOT_INVALID,
                message=(
                    f"Anti-op {guard.anti_op_id!r} slot {guard.slot} out of range for "
                    f"{target.op_id!r} (arity {len(target.inputs)})"
                ),
            )
        if target.inputs[guard.slot] != guard.inspects:
            return Refusal(
                code=RefusalCode.GUARD_SLOT_INVALID,
                message=(
                    f"Anti-op {guard.anti_op_id!r} inspects {guard.inspects.value}, "
                    f"but {target.op_id!r}[{guard.slot}] has colour "
                    f"{target.inputs[guard.slot].value}"
                ),
            )
        self._anti_ops[guard.anti_op_id] = guard
        return Ok(guard)

    @property
    def constructive_ops(self) -> tuple[OperadOp, ...]:
        return tuple(self._ops[k] for k in sorted(self._ops))

    @property
    def anti_ops(self) -> tuple[AntiOpGuard, ...]:
        return tuple(self._anti_ops[k] for k in sorted(self._anti_ops))

    def get_op(self, op_id: str) -> OperadOp | None:
        return self._ops.get(op_id)

    def guards_for_op(self, op_id: str) -> tuple[AntiOpGuard, ...]:
        return tuple(
            self._anti_ops[k]
            for k in sorted(self._anti_ops)
            if self._anti_ops[k].target_op_id == op_id
        )

    def to_inventory_dict(self) -> dict[str, Any]:
        """Serialize the full registered operad inventory deterministically."""
        return {
            "anti_ops": [
                {
                    "anti_op_id": g.anti_op_id,
                    "graft_site": g.graft_site.value,
                    "inspects": g.inspects.value,
                    "refusal_code": g.refusal_code.value,
                    "slot": g.slot,
                    "somatic_weight": g.somatic_weight.to_dict(),
                    "summary": g.summary,
                    "target_op_id": g.target_op_id,
                }
                for g in self.anti_ops
            ],
            "authority_effect": AUTHORITY_EFFECT_NONE,
            "ops": [op.to_dict() for op in self.constructive_ops],
        }

    def inventory_digest(self) -> str:
        """Compute SHA-256 over the canonical JSON of the live registered inventory."""
        return hashlib.sha256(
            canonical_json(self.to_inventory_dict()).encode("utf-8")
        ).hexdigest()

    def _validate_guards_against_tree_ops(
        self, tree_ops: tuple[OperadOp, ...]
    ) -> Result[None]:
        for op in tree_ops:
            for guard in self.guards_for_op(op.op_id):
                if guard.slot >= len(op.inputs):
                    return Refusal(
                        code=RefusalCode.GUARD_SLOT_INVALID,
                        message=(
                            f"Anti-op {guard.anti_op_id!r} slot {guard.slot} out of range for "
                            f"tree op {op.op_id!r} (arity {len(op.inputs)})"
                        ),
                        detail={
                            "anti_op_id": guard.anti_op_id,
                            "slot": guard.slot,
                            "target_op_id": op.op_id,
                        },
                    )
                if op.inputs[guard.slot] != guard.inspects:
                    return Refusal(
                        code=RefusalCode.GUARD_SLOT_INVALID,
                        message=(
                            f"Anti-op {guard.anti_op_id!r} inspects {guard.inspects.value}, "
                            f"but tree op {op.op_id!r}[{guard.slot}] has colour "
                            f"{op.inputs[guard.slot].value}"
                        ),
                        detail={
                            "anti_op_id": guard.anti_op_id,
                            "slot": guard.slot,
                            "target_op_id": op.op_id,
                        },
                    )
        return Ok(None)

    def screen_tree_ops(
        self,
        tree: PlanarTree,
        op_detectors: Mapping[str, OpDetectorFn],
        *,
        downgraded_anti_ops: frozenset[str] = frozenset(),
    ) -> Result[ScreeningOutcome]:
        """Run operation-local anti-op checks matching Lean `NodeAntiOp.checkOp`.

        Each detector receives only the individual `OperadOp` (never the surrounding
        tree), so pure op-local refusals remain monotone under planar grafting.
        """
        checked = validate_tree(tree)
        if checked.is_refusal:
            return checked

        tree_ops = collect_ops(tree)
        for op in tree_ops:
            if op.polarity is Polarity.MINUS:
                return Refusal(
                    code=RefusalCode.POLARITY_BLOCKED,
                    message=f"Tree contains MINUS polarity op {op.op_id!r}",
                    detail={"op_id": op.op_id},
                )
        guard_check = self._validate_guards_against_tree_ops(tree_ops)
        if guard_check.is_refusal:
            return guard_check

        cleared: list[str] = []
        seen_guard_ids: set[str] = set()
        for op in tree_ops:
            for guard in self.guards_for_op(op.op_id):
                detector = op_detectors.get(guard.anti_op_id)
                if detector is None:
                    return Refusal(
                        code=RefusalCode.DETECTOR_FAILED,
                        message=f"Missing detector for anti-op {guard.anti_op_id!r}",
                        detail={"anti_op_id": guard.anti_op_id, "target_op_id": op.op_id},
                    )
                try:
                    fired = detector(op)
                except Exception as exc:
                    return Refusal(
                        code=RefusalCode.DETECTOR_FAILED,
                        message=(
                            f"Detector for {guard.anti_op_id!r} raised "
                            f"{type(exc).__name__}: {exc}"
                        ),
                        detail={"anti_op_id": guard.anti_op_id, "exception": type(exc).__name__},
                    )

                if type(fired) is not bool:
                    return Refusal(
                        code=RefusalCode.DETECTOR_FAILED,
                        message=(
                            f"Detector for {guard.anti_op_id!r} returned non-bool "
                            f"{type(fired).__name__}"
                        ),
                        detail={"anti_op_id": guard.anti_op_id},
                    )

                if fired and guard.anti_op_id not in downgraded_anti_ops:
                    return Refusal(
                        code=guard.refusal_code,
                        message=(
                            f"Anti-op {guard.anti_op_id!r} blocked {op.op_id!r} "
                            f"at slot {guard.slot} ({guard.graft_site.value})"
                        ),
                        detail={
                            "anti_op_id": guard.anti_op_id,
                            "graft_site": guard.graft_site.value,
                            "slot": guard.slot,
                            "target_op_id": op.op_id,
                            "weight": format_fraction(guard.somatic_weight.weight),
                        },
                    )
                if guard.anti_op_id not in seen_guard_ids:
                    seen_guard_ids.add(guard.anti_op_id)
                    cleared.append(guard.anti_op_id)

        return Ok(
            ScreeningOutcome(
                cleared_anti_ops=tuple(cleared),
                authority_effect=AUTHORITY_EFFECT_NONE,
            )
        )

    def screen_tree(
        self,
        tree: PlanarTree,
        detectors: Mapping[str, DetectorFn],
        subject: Any,
        *,
        downgraded_anti_ops: frozenset[str] = frozenset(),
    ) -> Result[ScreeningOutcome]:
        """Run all anti-op guards attached to ops in `tree`. Fail-closed on any fired or failed guard.

        - Any guard whose detector returns True blocks execution with POLARITY_BLOCKED (or its declared refusal_code),
          unless that guard is explicitly marked DIAGNOSTIC_ONLY via `downgraded_anti_ops`.
        - A missing or raising detector fails closed with DETECTOR_FAILED (never silently cleared).
        - Subject is never mutated by screening (Prime Law 1).
        - Refusal monotonicity under grafting requires `detector(subject)` to be invariant
          under surrounding-tree grafting (for strict op-local monotonicity, use `screen_tree_ops`).
        """
        checked = validate_tree(tree)
        if checked.is_refusal:
            return checked

        tree_ops = collect_ops(tree)
        for op in tree_ops:
            if op.polarity is Polarity.MINUS:
                return Refusal(
                    code=RefusalCode.POLARITY_BLOCKED,
                    message=f"Tree contains MINUS polarity op {op.op_id!r}",
                    detail={"op_id": op.op_id},
                )
        guard_check = self._validate_guards_against_tree_ops(tree_ops)
        if guard_check.is_refusal:
            return guard_check
        cleared: list[str] = []
        seen_guard_ids: set[str] = set()

        for op in tree_ops:
            for guard in self.guards_for_op(op.op_id):
                if guard.anti_op_id in seen_guard_ids:
                    continue
                seen_guard_ids.add(guard.anti_op_id)

                detector = detectors.get(guard.anti_op_id)
                if detector is None:
                    return Refusal(
                        code=RefusalCode.DETECTOR_FAILED,
                        message=f"Missing detector for anti-op {guard.anti_op_id!r}",
                        detail={"anti_op_id": guard.anti_op_id, "target_op_id": op.op_id},
                    )
                try:
                    fired = detector(subject)
                except Exception as exc:
                    return Refusal(
                        code=RefusalCode.DETECTOR_FAILED,
                        message=(
                            f"Detector for {guard.anti_op_id!r} raised "
                            f"{type(exc).__name__}: {exc}"
                        ),
                        detail={"anti_op_id": guard.anti_op_id, "exception": type(exc).__name__},
                    )

                if type(fired) is not bool:
                    return Refusal(
                        code=RefusalCode.DETECTOR_FAILED,
                        message=(
                            f"Detector for {guard.anti_op_id!r} returned non-bool "
                            f"{type(fired).__name__}"
                        ),
                        detail={"anti_op_id": guard.anti_op_id},
                    )

                if fired and guard.anti_op_id not in downgraded_anti_ops:
                    return Refusal(
                        code=guard.refusal_code,
                        message=(
                            f"Anti-op {guard.anti_op_id!r} blocked {op.op_id!r} "
                            f"at slot {guard.slot} ({guard.graft_site.value})"
                        ),
                        detail={
                            "anti_op_id": guard.anti_op_id,
                            "graft_site": guard.graft_site.value,
                            "slot": guard.slot,
                            "target_op_id": op.op_id,
                            "weight": format_fraction(guard.somatic_weight.weight),
                        },
                    )
                cleared.append(guard.anti_op_id)

        return Ok(
            ScreeningOutcome(
                cleared_anti_ops=tuple(cleared),
                authority_effect=AUTHORITY_EFFECT_NONE,
            )
        )

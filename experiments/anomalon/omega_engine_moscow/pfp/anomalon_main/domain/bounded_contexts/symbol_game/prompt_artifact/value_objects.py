"""Value objects for PromptArtifact and EliminationReceipt.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Sequence

from omega_engine_pfp.domain.errors import REFUSAL_ARRAY_NOT_SORTED
from omega_engine_pfp.domain.shared_kernel import (
    ContentDigest,
    DemandId,
    Kind,
    ObstructionFamily,
    ObstructionId,
    ResidualColour,
    Summary,
)
from omega_engine_pfp.domain.validation import (
    MAX_DIGEST_REFS,
    _fail,
    _require_digest,
    _require_exact_dict,
    _require_fields,
    _require_stable_id,
    _require_string,
)
from omega_engine_pfp.domain.value_objects.wire_keys import (
    DEMAND_ITEM_WIRE_FIELDS,
    OBJECTIVE_TYPED_WIRE_FIELDS,
    OBSTRUCTION_HINT_WIRE_FIELDS,
    RESIDUAL_COLOURS,
    DemandItemWireKey,
    ObjectiveTypedWireKey,
    ObstructionHintWireKey,
)


@dataclass(frozen=True, slots=True)
class ObstructionHintV1:
    """One typed open obstruction hint bound inside a PromptArtifactV1."""

    obstruction_id: ObstructionId
    family: ObstructionFamily
    residual_colour: ResidualColour
    magnitude: float | None = None
    demand_id: DemandId | None = None
    prior_report_digests: tuple[ContentDigest, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.obstruction_id, ObstructionId):
            object.__setattr__(self, "obstruction_id", ObstructionId.from_str(self.obstruction_id))
        if not isinstance(self.family, ObstructionFamily):
            object.__setattr__(self, "family", ObstructionFamily.from_str(self.family))
        if not isinstance(self.residual_colour, ResidualColour):
            colour_val = (
                self.residual_colour.value
                if isinstance(self.residual_colour, ResidualColour)
                else str(self.residual_colour)
            )
            if colour_val not in RESIDUAL_COLOURS:
                _fail("obstruction residual_colour is unsupported")
            object.__setattr__(self, "residual_colour", ResidualColour(colour_val))
        if self.magnitude is not None:
            if type(self.magnitude) not in (int, float):
                _fail("magnitude must be a number or None")
            mag = float(self.magnitude)
            if not math.isfinite(mag):
                _fail("magnitude must be finite")
        if self.demand_id is not None and not isinstance(self.demand_id, DemandId):
            object.__setattr__(self, "demand_id", DemandId.from_str(self.demand_id))

        if type(self.prior_report_digests) is not tuple:
            _fail("prior_report_digests must be a tuple")
        if len(self.prior_report_digests) > MAX_DIGEST_REFS:
            _fail("prior_report_digests exceeds the resource limit")

        digests: list[ContentDigest] = []
        for d in self.prior_report_digests:
            if isinstance(d, ContentDigest):
                digests.append(d)
            else:
                _require_digest(d, "prior_report_digest")
                digests.append(ContentDigest.from_str(d))
        digests_tuple = tuple(digests)
        sorted_digests = tuple(sorted(set(digests_tuple), key=str))
        if sorted_digests != digests_tuple:
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        object.__setattr__(self, "prior_report_digests", digests_tuple)

    @classmethod
    def create(
        cls,
        *,
        obstruction_id: str | ObstructionId,
        family: str | ObstructionFamily,
        residual_colour: str | ResidualColour = ResidualColour.OPEN,
        magnitude: float | None = None,
        demand_id: str | DemandId | None = None,
        prior_report_digests: Sequence[str | ContentDigest] = (),
    ) -> ObstructionHintV1:
        if isinstance(residual_colour, ResidualColour):
            res_col = residual_colour
        elif str(residual_colour) in {c.value for c in ResidualColour}:
            res_col = ResidualColour(str(residual_colour))
        elif hasattr(ResidualColour, str(residual_colour).upper()):
            res_col = getattr(ResidualColour, str(residual_colour).upper())
        else:
            res_col = ResidualColour(str(residual_colour))
        return cls(
            obstruction_id=ObstructionId.from_str(obstruction_id),
            family=ObstructionFamily.from_str(family),
            residual_colour=res_col,
            magnitude=magnitude,
            demand_id=DemandId.from_str(demand_id) if demand_id is not None else None,
            prior_report_digests=tuple(
                d if isinstance(d, ContentDigest) else ContentDigest.from_str(d)
                for d in prior_report_digests
            ),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "obstruction_id": str(self.obstruction_id),
            "family": str(self.family),
            "residual_colour": (
                self.residual_colour.value
                if isinstance(self.residual_colour, ResidualColour)
                else str(self.residual_colour)
            ),
            "magnitude": self.magnitude,
            "demand_id": str(self.demand_id) if self.demand_id is not None else None,
            "prior_report_digests": [str(d) for d in self.prior_report_digests],
        }

    @classmethod
    def from_dict(cls, wire: Any) -> ObstructionHintV1:
        wire = _require_exact_dict(wire, "obstruction hint")
        _require_fields(wire, OBSTRUCTION_HINT_WIRE_FIELDS, "obstruction hint")
        digests_raw = wire["prior_report_digests"]
        if type(digests_raw) is not list:
            _fail("prior_report_digests must be an array")
        digests_tuple = tuple(
            _require_digest(item, f"prior_report_digests[{i}]")
            for i, item in enumerate(digests_raw)
        )
        if tuple(sorted(set(digests_tuple))) != digests_tuple:
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: prior_report_digests must be sorted and unique on wire"
            )
        return cls.create(
            obstruction_id=wire["obstruction_id"],
            family=wire["family"],
            residual_colour=wire["residual_colour"],
            magnitude=wire["magnitude"],
            demand_id=wire["demand_id"],
            prior_report_digests=digests_tuple,
        )


@dataclass(frozen=True, slots=True)
class DemandItemV1:
    """One typed demand item forcing a specific obligation."""

    demand_id: DemandId
    kind: Kind
    note: str | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.demand_id, DemandId):
            object.__setattr__(self, "demand_id", DemandId.from_str(self.demand_id))
        if not isinstance(self.kind, Kind):
            object.__setattr__(self, "kind", Kind.from_str(self.kind))
        if self.note is not None:
            _require_string(self.note, "note")

    @classmethod
    def create(
        cls,
        *,
        demand_id: str | DemandId,
        kind: str | Kind,
        note: str | None = None,
    ) -> DemandItemV1:
        return cls(
            demand_id=DemandId.from_str(demand_id),
            kind=Kind.from_str(kind),
            note=note,
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "demand_id": str(self.demand_id),
            "kind": str(self.kind),
            "note": self.note,
        }

    @classmethod
    def from_dict(cls, wire: Any) -> DemandItemV1:
        wire = _require_exact_dict(wire, "demand item")
        _require_fields(wire, DEMAND_ITEM_WIRE_FIELDS, "demand item")
        return cls.create(
            demand_id=wire["demand_id"],
            kind=wire["kind"],
            note=wire["note"],
        )


@dataclass(frozen=True, slots=True)
class ObjectiveTypedV1:
    """Structured typed objective replacing free prose expansion."""

    kind: Kind
    summary: Summary
    target_obstruction_ids: tuple[ObstructionId, ...] = ()
    target_demand_ids: tuple[DemandId, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.kind, Kind):
            if type(self.kind) is not str or not self.kind.strip():
                _fail("objective kind must be nonempty string")
            object.__setattr__(self, "kind", Kind.from_str(self.kind))
        if not isinstance(self.summary, Summary):
            if (
                type(self.summary) is not str
                or not self.summary
                or self.summary.strip() != self.summary
            ):
                _fail("objective summary must be nonempty and trimmed")
            object.__setattr__(self, "summary", Summary.from_str(self.summary))
        if type(self.target_obstruction_ids) is not tuple:
            _fail("target_obstruction_ids must be a tuple")
        obs: list[ObstructionId] = []
        for idx, item in enumerate(self.target_obstruction_ids):
            if isinstance(item, ObstructionId):
                obs.append(item)
            else:
                _require_stable_id(item, f"target_obstruction_ids[{idx}]")
                obs.append(ObstructionId.from_str(item))
        obs_tuple = tuple(obs)
        if tuple(sorted(set(obs_tuple), key=lambda x: x.value)) != obs_tuple:
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        object.__setattr__(self, "target_obstruction_ids", obs_tuple)

        if type(self.target_demand_ids) is not tuple:
            _fail("target_demand_ids must be a tuple")
        dems: list[DemandId] = []
        for idx, item in enumerate(self.target_demand_ids):
            if isinstance(item, DemandId):
                dems.append(item)
            else:
                _require_stable_id(item, f"target_demand_ids[{idx}]")
                dems.append(DemandId.from_str(item))
        dem_tuple = tuple(dems)
        if tuple(sorted(set(dem_tuple), key=lambda x: x.value)) != dem_tuple:
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        object.__setattr__(self, "target_demand_ids", dem_tuple)

    @classmethod
    def create(
        cls,
        *,
        kind: str | Kind = "prompt_turn",
        summary: str | Summary = "structured prompt turn",
        target_obstruction_ids: Sequence[str | ObstructionId] = (),
        target_demand_ids: Sequence[str | DemandId] = (),
    ) -> ObjectiveTypedV1:
        return cls(
            kind=Kind.from_str(kind),
            summary=Summary.from_str(summary),
            target_obstruction_ids=tuple(
                x if isinstance(x, ObstructionId) else ObstructionId.from_str(x)
                for x in target_obstruction_ids
            ),
            target_demand_ids=tuple(
                x if isinstance(x, DemandId) else DemandId.from_str(x)
                for x in target_demand_ids
            ),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": str(self.kind),
            "summary": str(self.summary),
            "target_obstruction_ids": [str(x) for x in self.target_obstruction_ids],
            "target_demand_ids": [str(x) for x in self.target_demand_ids],
        }

    @classmethod
    def from_dict(cls, wire: Any) -> ObjectiveTypedV1:
        wire = _require_exact_dict(wire, "objective_typed")
        _require_fields(wire, OBJECTIVE_TYPED_WIRE_FIELDS, "objective_typed")
        obs_raw = wire["target_obstruction_ids"]
        if type(obs_raw) is not list:
            _fail("target_obstruction_ids must be an array")
        obs_tuple = tuple(
            _require_stable_id(item, f"target_obstruction_ids[{i}]")
            for i, item in enumerate(obs_raw)
        )
        if tuple(sorted(set(obs_tuple))) != obs_tuple:
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: target_obstruction_ids must be sorted and unique on wire"
            )

        dem_raw = wire["target_demand_ids"]
        if type(dem_raw) is not list:
            _fail("target_demand_ids must be an array")
        dem_tuple = tuple(
            _require_stable_id(item, f"target_demand_ids[{i}]")
            for i, item in enumerate(dem_raw)
        )
        if tuple(sorted(set(dem_tuple))) != dem_tuple:
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: target_demand_ids must be sorted and unique on wire"
            )

        return cls.create(
            kind=wire["kind"],
            summary=wire["summary"],
            target_obstruction_ids=obs_tuple,
            target_demand_ids=dem_tuple,
        )


__all__ = [
    "DEMAND_ITEM_WIRE_FIELDS",
    "DemandItemV1",
    "DemandItemWireKey",
    "OBJECTIVE_TYPED_WIRE_FIELDS",
    "OBSTRUCTION_HINT_WIRE_FIELDS",
    "ObjectiveTypedV1",
    "ObjectiveTypedWireKey",
    "ObstructionHintV1",
    "ObstructionHintWireKey",
    "RESIDUAL_COLOURS",
]

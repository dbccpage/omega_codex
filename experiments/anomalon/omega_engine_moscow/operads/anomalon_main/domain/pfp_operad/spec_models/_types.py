"""Shared type aliases and helpers for OEPFP specification metadata."""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from typing import Annotated, Literal, Self

from pydantic import (
    AfterValidator,
    BaseModel,
    ConfigDict,
    Field,
    StrictInt,
    StrictStr,
    model_validator,
)

Identifier = Annotated[
    StrictStr, Field(min_length=1, max_length=128, pattern=r"^[A-Za-z][A-Za-z0-9_.:-]*$")
]
Digest = Annotated[StrictStr, Field(pattern=r"^[0-9a-f]{64}$")]
Natural = Annotated[StrictInt, Field(ge=0, le=1_048_576)]
Positive = Annotated[StrictInt, Field(ge=1, le=1_048_576)]


def _canonical_rational(value: str) -> str:
    try:
        parsed = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("expected a canonical exact rational string") from error
    if str(parsed) != value:
        raise ValueError("noncanonical rational alias")
    return value


RationalToken = Annotated[
    StrictStr, Field(min_length=1, max_length=4096), AfterValidator(_canonical_rational)
]

DPO_OWNER = "omega_engine_pfp.domain.rewriting.finite_dpo.apply_registered_rule"
DENSITY_OWNER = "omega_quantum_physics::density_matrix::ExactDensityMatrix"
DPO_OBLIGATIONS = frozenset(
    {
        "monic_interfaces",
        "injective_match",
        "dangling",
        "identification",
        "attribute_compatibility",
        "pushout_complement",
        "pushout",
        "critical_pair_coverage",
        "critical_pair_joinability",
        "well_founded_termination",
    }
)


def _unique(values: tuple, key: str) -> dict:
    indexed = {getattr(value, key): value for value in values}
    if len(indexed) != len(values):
        raise ValueError(f"duplicate {key}")
    return indexed


def _artifact_references(value: object):
    if isinstance(value, BaseModel):
        for name in type(value).model_fields:
            child = getattr(value, name)
            if name == "artifact_id" or name.endswith("_artifact_id"):
                if child is not None:
                    yield child
            elif name.endswith("_artifact_ids"):
                yield from child
            else:
                yield from _artifact_references(child)
    elif isinstance(value, tuple):
        for child in value:
            yield from _artifact_references(child)


def _require_owner_source(artifacts: dict, artifact_id: str, path: str) -> None:
    if artifacts[artifact_id].path != path:
        raise ValueError("owner source artifact does not name the existing declared owner")


def _unique_json_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result

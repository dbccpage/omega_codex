"""OP-18 — Day-2 subcolour refinement, erasure, and 5-axis lifecycle facets.

Implements the Day-2 specification in ``docs/02_roadmap_v0_to_v1rc.md``:
- Closed 8 settled ``Base.sub`` subcolours imported from ``colours.SETTLED_SUBCOLOURS``.
- ``OI2_PORT`` port parser (accepts canonical ``C_10`` base colours or settled
  ``Base.sub`` subcolours; rejects undeclared subcolours and non-strings) plus
  strict ``parse_subcolour`` requiring a settled ``Base.sub`` port.
- ``OI5_REFINES`` subcolour refinement, base erasure projection, exact swap
  falsifier (``COLOUR_MISMATCH``), and coarse-to-fine planar tree refinement.
- 5-axis lifecycle facet model (``DeclarationFacet``, ``SchemaBindingFacet``,
  ``ExecutorBindingFacet``, ``ValidationFacet``, ``TermsFacet``) and
  ``LifecycleFacets`` / ``check_facet_names``.

Exact strings, enums, and ints only; zero floats. AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping, Sequence

from .colours import (
    AUTHORITY_EFFECT_NONE,
    CANONICAL_COLOURS,
    SETTLED_SUBCOLOURS,
    Colour,
    Ok,
    Refusal,
    RefusalCode,
    Result,
)

FACET_NAMES: tuple[str, ...] = (
    "Declaration",
    "SchemaBinding",
    "ExecutorBinding",
    "Validation",
    "Terms",
)


class DeclarationFacet(str, Enum):
    DECLARED = "Declared"
    ABSTRACT = "Abstract"
    SYNTHESIZED = "Synthesized"


class SchemaBindingFacet(str, Enum):
    UNBOUND = "Unbound"
    BOUND = "Bound"
    ANY_SCHEMA = "AnySchema"


class ExecutorBindingFacet(str, Enum):
    UNBOUND = "Unbound"
    BOUND = "Bound"
    EXTERNAL_SERVICE = "ExternalService"


class ValidationFacet(str, Enum):
    UNCHECKED = "Unchecked"
    VALIDATED = "Validated"
    FAILED = "Failed"


class TermsFacet(str, Enum):
    UNHELD = "Unheld"
    HELD = "Held"
    RETIRED = "Retired"

    @classmethod
    def parse(cls, raw: object) -> Result[TermsFacet]:
        """Parse an exact TermsFacet value without silent coercion."""
        return _parse_enum_value(cls, raw, "Terms")


@dataclass(frozen=True)
class PortColour:
    """Validated port colour: either a C_10 base colour or a settled Base.sub subcolour."""

    base: Colour
    subcolour: str | None = None
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        if not isinstance(self.base, Colour):
            raise TypeError("PortColour.base must be a Colour")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("PortColour must carry AuthorityEffect == 'None'")
        if self.subcolour is not None:
            if self.subcolour not in SETTLED_SUBCOLOURS:
                raise ValueError(f"Undeclared subcolour {self.subcolour!r}")
            owner = self.subcolour.split(".", 1)[0]
            if owner != self.base.value:
                raise ValueError(f"Subcolour {self.subcolour!r} does not refine {self.base.value!r}")

    @property
    def raw(self) -> str:
        return self.subcolour if self.subcolour is not None else self.base.value

    @property
    def is_subcolour(self) -> bool:
        return self.subcolour is not None

    def erase(self) -> Colour:
        """Erasure projection: Base.sub -> Base."""
        return self.base

    def to_dict(self) -> dict[str, Any]:
        return {
            "authority_effect": self.authority_effect,
            "base": self.base.value,
            "raw": self.raw,
            "subcolour": self.subcolour,
        }


def _parse_base_enum(raw_base: str) -> Result[Colour]:
    for member in Colour:
        if member.value == raw_base:
            return Ok(member)
    return Refusal(
        code=RefusalCode.OI2_PORT,
        message=f"Base colour {raw_base!r} is outside closed C_10",
        detail={"rule": "OI2_PORT", "raw_base": raw_base},
    )


def parse_port(raw: object) -> Result[PortColour]:
    """OI2_PORT: accept canonical C_10 base colours or settled Base.sub subcolours."""
    if type(raw) is not str:
        return Refusal(
            code=RefusalCode.OI2_PORT,
            message=f"Port colour must be a str, got {type(raw).__name__}",
            detail={"rule": "OI2_PORT", "raw_type": type(raw).__name__},
        )
    if "." not in raw:
        base_res = _parse_base_enum(raw)
        if isinstance(base_res, Refusal):
            return base_res
        return Ok(PortColour(base=base_res.value, subcolour=None))

    parts = raw.split(".")
    if len(parts) != 2 or not parts[0] or not parts[1]:
        return Refusal(
            code=RefusalCode.OI2_PORT,
            message=f"{raw!r} is not a well-formed Base.sub port",
            detail={"rule": "OI2_PORT", "raw": raw},
        )
    base_res = _parse_base_enum(parts[0])
    if isinstance(base_res, Refusal):
        return base_res
    if raw not in SETTLED_SUBCOLOURS:
        return Refusal(
            code=RefusalCode.OI2_PORT,
            message=f"Subcolour {raw!r} is not in settled Base.sub set",
            detail={"rule": "OI2_PORT", "raw": raw},
        )
    return Ok(PortColour(base=base_res.value, subcolour=raw))


def parse_subcolour(raw: object) -> Result[PortColour]:
    """Strict Base.sub parser: rejects bare base colours and undeclared subcolours with OI2_PORT."""
    if type(raw) is not str:
        return Refusal(
            code=RefusalCode.OI2_PORT,
            message=f"Subcolour must be a str, got {type(raw).__name__}",
            detail={"rule": "OI2_PORT", "raw_type": type(raw).__name__},
        )
    parts = raw.split(".")
    if len(parts) != 2 or not parts[0] or not parts[1]:
        return Refusal(
            code=RefusalCode.OI2_PORT,
            message=f"{raw!r} is not a strict Base.sub port",
            detail={"rule": "OI2_PORT", "raw": raw},
        )
    return parse_port(raw)


def erase(port: PortColour | str) -> Result[Colour]:
    """Project a valid port or settled subcolour string onto its base C_10 Colour."""
    if isinstance(port, PortColour):
        return Ok(port.erase())
    parsed = parse_port(port)
    if isinstance(parsed, Refusal):
        return parsed
    return Ok(parsed.value.erase())


def refines(actual: object, expected_base: Colour | str) -> bool:
    """Return True iff `actual` is a valid settled subcolour whose erased base equals `expected_base`."""
    parsed = parse_subcolour(actual) if not isinstance(actual, PortColour) else Ok(actual)
    if isinstance(parsed, Refusal) or not parsed.value.is_subcolour:
        return False
    base_res = Ok(expected_base) if isinstance(expected_base, Colour) else _parse_base_enum(expected_base)
    if isinstance(base_res, Refusal):
        return False
    return parsed.value.erase() == base_res.value


def check_port_refines_base(expected_base: Colour | str, actual: object) -> Result[PortColour]:
    """Validate `actual` via parse_port and check its erased base matches `expected_base`."""
    base_res = Ok(expected_base) if isinstance(expected_base, Colour) else Colour.parse(expected_base)
    if isinstance(base_res, Refusal):
        return base_res
    parsed = parse_port(actual)
    if isinstance(parsed, Refusal):
        return parsed
    if parsed.value.erase() != base_res.value:
        return Refusal(
            code=RefusalCode.COLOUR_MISMATCH,
            message=(
                f"OI5_REFINES: {parsed.value.raw!r} erases to "
                f"{parsed.value.erase().value!r}, not {base_res.value.value!r}"
            ),
            detail={
                "rule": "OI5_REFINES",
                "actual": parsed.value.raw,
                "erased_base": parsed.value.erase().value,
                "expected_base": base_res.value.value,
            },
        )
    return parsed


def check_exact_subcolour(expected: str, actual: object) -> Result[PortColour]:
    """Strict subcolour port check (Day-2 swap falsifier): swapping distinct subcolours fails."""
    exp_parsed = parse_subcolour(expected)
    if isinstance(exp_parsed, Refusal):
        return exp_parsed
    act_parsed = parse_subcolour(actual)
    if isinstance(act_parsed, Refusal):
        return act_parsed
    if act_parsed.value.raw != exp_parsed.value.raw:
        return Refusal(
            code=RefusalCode.COLOUR_MISMATCH,
            message=(
                f"OI5_REFINES: expected {exp_parsed.value.raw!r}, "
                f"got {act_parsed.value.raw!r} (erased bases: "
                f"{exp_parsed.value.erase().value!r} vs {act_parsed.value.erase().value!r})"
            ),
            detail={
                "rule": "OI5_REFINES",
                "actual": act_parsed.value.raw,
                "expected": exp_parsed.value.raw,
                "erased_actual": act_parsed.value.erase().value,
                "erased_expected": exp_parsed.value.erase().value,
            },
        )
    return act_parsed


def check_tree_refines_coarse(
    fine_leaves: Sequence[object],
    fine_root: object,
    coarse_inputs: Sequence[object],
    coarse_output: object,
) -> Result[dict[str, Any]]:
    """OI5_REFINES: verify ordered leaf and root base erasures match the coarse op boundary."""
    if not isinstance(fine_leaves, Sequence) or isinstance(fine_leaves, (str, bytes, bytearray, memoryview)):
        return Refusal(code=RefusalCode.OI5_REFINES, message="fine_leaves must be a sequence")
    if not isinstance(coarse_inputs, Sequence) or isinstance(coarse_inputs, (str, bytes, bytearray, memoryview)):
        return Refusal(code=RefusalCode.OI5_REFINES, message="coarse_inputs must be a sequence")

    parsed_leaves: list[PortColour] = []
    for raw_leaf in fine_leaves:
        res = parse_port(raw_leaf)
        if isinstance(res, Refusal):
            return res
        parsed_leaves.append(res.value)

    root_res = parse_port(fine_root)
    if isinstance(root_res, Refusal):
        return root_res

    parsed_coarse_inputs: list[Colour] = []
    for raw_in in coarse_inputs:
        res_c = Colour.parse(raw_in)
        if isinstance(res_c, Refusal):
            return res_c
        parsed_coarse_inputs.append(res_c.value)

    coarse_out_res = Colour.parse(coarse_output)
    if isinstance(coarse_out_res, Refusal):
        return coarse_out_res

    erased_leaves = [p.erase() for p in parsed_leaves]
    if erased_leaves != parsed_coarse_inputs:
        return Refusal(
            code=RefusalCode.OI5_REFINES,
            message=(
                f"OI5_REFINES: erased leaves {[c.value for c in erased_leaves]} "
                f"do not match coarse inputs {[c.value for c in parsed_coarse_inputs]}"
            ),
            detail={
                "rule": "OI5_REFINES",
                "coarse_inputs": [c.value for c in parsed_coarse_inputs],
                "erased_leaves": [c.value for c in erased_leaves],
            },
        )

    if root_res.value.erase() != coarse_out_res.value:
        return Refusal(
            code=RefusalCode.OI5_REFINES,
            message=(
                f"OI5_REFINES: erased root {root_res.value.erase().value!r} "
                f"does not match coarse output {coarse_out_res.value.value!r}"
            ),
            detail={
                "rule": "OI5_REFINES",
                "coarse_output": coarse_out_res.value.value,
                "erased_root": root_res.value.erase().value,
            },
        )

    return Ok(
        {
            "authority_effect": AUTHORITY_EFFECT_NONE,
            "coarse_inputs": [c.value for c in parsed_coarse_inputs],
            "coarse_output": coarse_out_res.value.value,
            "erased_leaves": [c.value for c in erased_leaves],
            "erased_root": root_res.value.erase().value,
            "fine_leaves": [p.raw for p in parsed_leaves],
            "fine_root": root_res.value.raw,
        }
    )


def _parse_enum_value(enum_cls: type[Enum], raw: object, axis: str) -> Result[Any]:
    if type(raw) is not str:
        return Refusal(
            code=RefusalCode.FACET_INVALID,
            message=f"{axis} facet must be a str, got {type(raw).__name__}",
            detail={"axis": axis, "raw_type": type(raw).__name__},
        )
    for member in enum_cls:
        if member.value == raw:
            return Ok(member)
    return Refusal(
        code=RefusalCode.FACET_INVALID,
        message=f"Invalid {axis} facet value {raw!r}",
        detail={"axis": axis, "raw": raw},
    )


@dataclass(frozen=True)
class LifecycleFacets:
    """5-axis orthogonal lifecycle facet state (uses Terms rather than legacy admission)."""

    declaration: DeclarationFacet
    schema_binding: SchemaBindingFacet
    executor_binding: ExecutorBindingFacet
    validation: ValidationFacet
    terms: TermsFacet
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("LifecycleFacets must carry AuthorityEffect == 'None'")

    @property
    def is_executable(self) -> bool:
        return (
            self.declaration is DeclarationFacet.DECLARED
            and self.schema_binding is SchemaBindingFacet.BOUND
            and self.executor_binding is ExecutorBindingFacet.BOUND
            and self.validation is ValidationFacet.VALIDATED
            and self.terms is TermsFacet.HELD
        )

    @classmethod
    def parse(cls, mapping: object) -> Result[LifecycleFacets]:
        if not isinstance(mapping, Mapping):
            return Refusal(
                code=RefusalCode.FACET_INVALID,
                message="Lifecycle facets payload must be a mapping",
            )
        keys = tuple(mapping.keys())
        if not all(type(k) is str for k in keys):
            return Refusal(
                code=RefusalCode.FACET_INVALID,
                message="Lifecycle facet keys must be strings",
            )
        unknown = sorted(k for k in keys if k not in FACET_NAMES)
        if unknown:
            return Refusal(
                code=RefusalCode.FACET_UNKNOWN,
                message=f"Unknown lifecycle facets: {unknown}",
                detail={"unknown": unknown},
            )
        missing = [axis for axis in FACET_NAMES if axis not in mapping]
        if missing:
            return Refusal(
                code=RefusalCode.FACET_MISSING,
                message=f"Missing lifecycle facets: {missing}",
                detail={"missing": missing},
            )
        decl = _parse_enum_value(DeclarationFacet, mapping["Declaration"], "Declaration")
        if isinstance(decl, Refusal):
            return decl
        sb = _parse_enum_value(SchemaBindingFacet, mapping["SchemaBinding"], "SchemaBinding")
        if isinstance(sb, Refusal):
            return sb
        eb = _parse_enum_value(ExecutorBindingFacet, mapping["ExecutorBinding"], "ExecutorBinding")
        if isinstance(eb, Refusal):
            return eb
        val = _parse_enum_value(ValidationFacet, mapping["Validation"], "Validation")
        if isinstance(val, Refusal):
            return val
        tms = _parse_enum_value(TermsFacet, mapping["Terms"], "Terms")
        if isinstance(tms, Refusal):
            return tms
        return Ok(
            cls(
                declaration=decl.value,
                schema_binding=sb.value,
                executor_binding=eb.value,
                validation=val.value,
                terms=tms.value,
            )
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "Declaration": self.declaration.value,
            "ExecutorBinding": self.executor_binding.value,
            "SchemaBinding": self.schema_binding.value,
            "Terms": self.terms.value,
            "Validation": self.validation.value,
            "authority_effect": self.authority_effect,
            "executable": self.is_executable,
        }


def check_facet_names(facets: Sequence[object]) -> Result[tuple[str, ...]]:
    """Validate that a lifecycle facet axis list contains all 5 axes cleanly."""
    if not isinstance(facets, Sequence) or isinstance(facets, (str, bytes, bytearray, memoryview)):
        return Refusal(
            code=RefusalCode.FACET_INVALID,
            message="facets must be a sequence of axis names",
        )
    items: list[str] = []
    for item in facets:
        if type(item) is not str:
            return Refusal(
                code=RefusalCode.FACET_INVALID,
                message=f"Facet name must be str, got {type(item).__name__}",
            )
        items.append(item)
    if len(set(items)) != len(items):
        return Refusal(
            code=RefusalCode.FACET_DUPLICATE,
            message="A lifecycle facet repeats",
        )
    unknown = sorted(f for f in items if f not in FACET_NAMES)
    if unknown:
        return Refusal(
            code=RefusalCode.FACET_UNKNOWN,
            message=f"Unknown lifecycle facets: {unknown}",
            detail={"unknown": unknown},
        )
    missing = [f for f in FACET_NAMES if f not in items]
    if missing:
        return Refusal(
            code=RefusalCode.FACET_MISSING,
            message=f"Missing lifecycle facets: {missing}",
            detail={"missing": missing},
        )
    return Ok(tuple(items))


__all__ = [
    "CANONICAL_COLOURS",
    "DeclarationFacet",
    "ExecutorBindingFacet",
    "FACET_NAMES",
    "LifecycleFacets",
    "PortColour",
    "SETTLED_SUBCOLOURS",
    "SchemaBindingFacet",
    "TermsFacet",
    "ValidationFacet",
    "check_exact_subcolour",
    "check_facet_names",
    "check_port_refines_base",
    "check_tree_refines_coarse",
    "erase",
    "parse_port",
    "parse_subcolour",
    "refines",
]

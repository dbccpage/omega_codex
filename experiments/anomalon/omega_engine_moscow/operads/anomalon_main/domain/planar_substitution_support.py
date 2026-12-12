from __future__ import annotations

from typing import TYPE_CHECKING

from omega_engine_operations.domain.rop.result import Err, Ok, Result

if TYPE_CHECKING:
    from .operad_operation import OperadOperation
    from .port_colour import PortColour
    from .substitution_error import SubstitutionError

OPERAD_COLOURS = frozenset(
    {"Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt", "State"}
)

SETTLED_SUBCOLOURS = frozenset(
    {
        "Audit.hype_hits",
        "Audit.lint_diff",
        "Audit.sfh_findings",
        "Audit.shadow_violations",
        "Audit.layout_findings",
        "Audit.verdict",
        "Code.purged",
        "Ledger.source_hashes",
    }
)

ADMITTED_PORT_COLOURS = OPERAD_COLOURS | SETTLED_SUBCOLOURS


def parse_port(raw: object) -> Result[PortColour, SubstitutionError]:
    """OP-18 OI2_PORT: accept C_10 base colours or the 8 settled Base.sub subcolours."""
    from .port_colour import PortColour
    from .substitution_error import SubstitutionError

    if type(raw) is not str:
        return Err(SubstitutionError("OI2_PORT", f"port colour must be str, got {type(raw).__name__}"))
    if "." not in raw:
        if raw not in OPERAD_COLOURS:
            return Err(SubstitutionError("OI2_PORT", f"base colour {raw!r} is outside closed C_10"))
        return Ok(PortColour(base=raw, subcolour=None))
    parts = raw.split(".")
    if len(parts) != 2 or not parts[0] or not parts[1]:
        return Err(SubstitutionError("OI2_PORT", f"{raw!r} is not a well-formed Base.sub port"))
    if parts[0] not in OPERAD_COLOURS:
        return Err(SubstitutionError("OI2_PORT", f"base colour {parts[0]!r} is outside closed C_10"))
    if raw not in SETTLED_SUBCOLOURS:
        return Err(SubstitutionError("OI2_PORT", f"subcolour {raw!r} is not in settled Base.sub set"))
    return Ok(PortColour(base=parts[0], subcolour=raw))


def parse_subcolour(raw: object) -> Result[PortColour, SubstitutionError]:
    """Strict Base.sub parser: rejects bare base colours and undeclared subcolours."""
    from .substitution_error import SubstitutionError

    if type(raw) is not str or "." not in raw:
        return Err(SubstitutionError("OI2_PORT", f"{raw!r} is not a strict Base.sub port"))
    return parse_port(raw)


def erase(port: PortColour | str) -> Result[str, SubstitutionError]:
    """Erasure projection: Base.sub -> Base (or Base -> Base)."""
    from .port_colour import PortColour

    if isinstance(port, PortColour):
        return Ok(port.erase())
    parsed = parse_port(port)
    if parsed.is_err:
        return Err(parsed.error)
    return Ok(parsed.value.erase())


def refines(actual: object, expected_base: str) -> bool:
    """Return True iff `actual` is a settled subcolour whose erased base equals `expected_base`."""
    from .port_colour import PortColour

    if type(expected_base) is not str or expected_base not in OPERAD_COLOURS:
        return False
    parsed = Ok(actual) if isinstance(actual, PortColour) else parse_subcolour(actual)
    if parsed.is_err or not parsed.value.is_subcolour:
        return False
    return parsed.value.erase() == expected_base


def substitute(
    theta: OperadOperation, index: int, phi: OperadOperation
) -> Result[OperadOperation, SubstitutionError]:
    from .substitution_error import SubstitutionError

    try:
        return Ok(_substitute(theta, index, phi))
    except SubstitutionError as error:
        return Err(error)


def _substitute(theta: OperadOperation, index: int, phi: OperadOperation) -> OperadOperation:
    """Compute $\\theta \\circ_i \\phi$, or refuse.

    Admissible exactly when $\\phi$'s target colour is the colour $\\theta$
    expects at slot `index`. The composite consumes $\\theta$'s inputs with slot
    `index` replaced by all of $\\phi$'s, in place -- which is what makes the
    substitution *planar*: the order of the remaining inputs is preserved.
    """
    from .operad_operation import OperadOperation
    from .substitution_error import SubstitutionError

    if type(theta) is not OperadOperation or type(phi) is not OperadOperation:
        raise SubstitutionError("BAD_OPERATION", "both arguments must be operations")
    if type(index) is not int or type(index) is bool:
        raise SubstitutionError("BAD_INDEX", "index must be an exact integer")
    if not 0 <= index < theta.arity:
        raise SubstitutionError(
            "INDEX_OUT_OF_RANGE",
            f"{theta.name} has arity {theta.arity}; slot {index} does not exist",
        )
    expected = theta.source_colours[index]
    if phi.target_colour != expected:
        raise SubstitutionError(
            "COLOUR_MISMATCH",
            f"{theta.name} expects {expected!r} at slot {index}, but {phi.name} produces {phi.target_colour!r}",
        )
    merged_holds = tuple(dict.fromkeys((*theta.holds_on, *phi.holds_on)))
    merged_supplies = tuple(dict.fromkeys((*theta.supplies_terms, *phi.supplies_terms)))
    return OperadOperation(
        name=f"({theta.name} o_{index} {phi.name})",
        source_colours=theta.source_colours[:index]
        + phi.source_colours
        + theta.source_colours[index + 1 :],
        target_colour=theta.target_colour,
        holds_on=merged_holds,
        supplies_terms=merged_supplies,
    )


def is_admissible(theta: OperadOperation, index: int, phi: OperadOperation) -> bool:
    """Whether a substitution would be admitted, without raising."""
    return substitute(theta, index, phi).is_ok


def associativity_witness(
    theta: OperadOperation, i: int, phi: OperadOperation, j: int, psi: OperadOperation
) -> Result[OperadOperation, SubstitutionError]:
    from .substitution_error import SubstitutionError

    try:
        return Ok(_associativity_witness(theta, i, phi, j, psi))
    except SubstitutionError as error:
        return Err(error)


def _associativity_witness(
    theta: OperadOperation, i: int, phi: OperadOperation, j: int, psi: OperadOperation
) -> OperadOperation:
    """Witness that nesting order does not matter, or refuse.

    The operad axiom: substituting `psi` into `phi`'s slot `j` and the result
    into `theta`'s slot `i` must equal substituting `phi` into `theta` first and
    then `psi` into the slot `phi` now occupies -- which has shifted to
    ``i + j``, because `phi`'s inputs were spliced in ahead of it.

    The witness is the composite itself. Returning it rather than a boolean means
    a caller that wants the proof gets the object, and a caller that wants the
    verdict can still ask.
    """
    from .substitution_error import SubstitutionError

    inner = _substitute(phi, j, psi)
    left = _substitute(theta, i, inner)
    outer = _substitute(theta, i, phi)
    right = _substitute(outer, i + j, psi)
    if left.source_colours != right.source_colours:
        raise SubstitutionError(
            "ASSOCIATIVITY_VIOLATED",
            f"nesting order changed the composite's inputs: {left.source_colours} vs {right.source_colours}",
        )
    if left.target_colour != right.target_colour:
        raise SubstitutionError(
            "ASSOCIATIVITY_VIOLATED",
            f"nesting order changed the composite's output: {left.target_colour} vs {right.target_colour}",
        )
    return left


def admissible_substitutions(
    operations: tuple[OperadOperation, ...],
) -> tuple[tuple[str, int, str], ...]:
    """Every (theta, slot, phi) the garden admits."""
    return tuple(
        (
            (theta.name, index, phi.name)
            for theta in operations
            for index in range(theta.arity)
            for phi in operations
            if phi.target_colour == theta.source_colours[index]
        )
    )


_EXPORTS = [
    "ADMITTED_PORT_COLOURS",
    "OPERAD_COLOURS",
    "OperadOperation",
    "PortColour",
    "SETTLED_SUBCOLOURS",
    "SubstitutionError",
    "admissible_substitutions",
    "associativity_witness",
    "erase",
    "is_admissible",
    "parse_port",
    "parse_subcolour",
    "refines",
    "substitute",
]

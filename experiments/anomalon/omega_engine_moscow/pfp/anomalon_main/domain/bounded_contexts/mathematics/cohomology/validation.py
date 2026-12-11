"""Exact input and scope checks shared by transport and certificate verification.

The parsers validate wire shapes; the witnessed scope defects are decided by
the native host. AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping

from omega_engine_pfp.domain.ports.pfp_math_port import PfpMathPort, get_pfp_math_port


def exact_fraction(value: Any) -> Fraction:
    """Accept exact rational values; JSON rational strings must be canonical."""
    if type(value) is int or type(value) is Fraction:
        return Fraction(value)
    if type(value) is not str:
        raise ValueError("Rationals must be canonical strings or exact integers, not floats/bools")
    try:
        parsed = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"Invalid rational: {value!r}") from exc
    if str(parsed) != value:
        raise ValueError(f"Noncanonical rational: {value!r}")
    return parsed


def _sequence(value: Any, label: str) -> list[Any] | tuple[Any, ...]:
    if not isinstance(value, (list, tuple)):
        raise ValueError(f"{label} must be a list")
    return value


def _mapping(value: Any, label: str) -> Mapping[Any, Any]:
    if not isinstance(value, Mapping):
        raise ValueError(f"{label} must be an object")
    return value


def _identifier(value: Any) -> str:
    if type(value) not in (str, int) or not str(value) or "->" in str(value):
        raise ValueError(f"Invalid identifier: {value!r}")
    return str(value)


def _identifiers(value: Any, label: str) -> list[str]:
    result = [_identifier(item) for item in _sequence(value, label)]
    if len(set(result)) != len(result):
        raise ValueError(f"Duplicate {label}")
    return result


def exact_values(value: Any, allowed_keys: set[str], label: str) -> dict[str, Fraction]:
    """Read a sparse exact vector without ignoring unknown coordinates."""
    result: dict[str, Fraction] = {}
    for raw_key, raw_value in _mapping(value, label).items():
        if isinstance(raw_key, tuple) and len(raw_key) == 2:
            key = "->".join(_identifier(item) for item in raw_key)
        elif type(raw_key) in (str, int):
            key = str(raw_key)
        else:
            raise ValueError(f"Invalid {label} coordinate: {raw_key!r}")
        if key not in allowed_keys or key in result:
            raise ValueError(f"Unknown or duplicate {label} coordinate: {key!r}")
        result[key] = exact_fraction(raw_value)
    return result


def parse_c011_case(
    case: Mapping[str, Any],
) -> tuple[list[str], list[tuple[str, str]], dict[str, Fraction], dict[str, Fraction]]:
    """Validate C011 shapes and exact scalars, leaving scope defects observable."""
    _mapping(case, "case")
    nodes = _identifiers(case.get("nodes"), "nodes")
    edges: list[tuple[str, str]] = []
    for raw_edge in _sequence(case.get("edges"), "edges"):
        edge = _sequence(raw_edge, "edge")
        if len(edge) != 2:
            raise ValueError("Each C011 edge must have exactly two endpoints")
        edges.append((_identifier(edge[0]), _identifier(edge[1])))
    if len(set(edges)) != len(edges):
        raise ValueError("Parallel C011 edges require distinct wire coordinates")
    edge_keys = {f"{u}->{v}" for u, v in edges}
    claims = exact_values(case.get("claims", {}), edge_keys, "claims")
    weights = exact_values(case.get("weights", {}), edge_keys, "weights")
    return nodes, edges, claims, weights


def scope_violations(case: Mapping[str, Any], *, port: PfpMathPort | None = None) -> list[dict[str, str]]:
    """Return independently witnessed C011/C012 defects, or reject malformed input.

    The defects are decided natively (``cohomology_scope_violations``); a
    malformed case raises ValueError with the native message.
    """
    from .certificate_checker import wire_value

    return (port or get_pfp_math_port()).cohomology_scope_violations(wire_value(case))


def scope_violation(case: Mapping[str, Any], *, port: PfpMathPort | None = None) -> dict[str, str] | None:
    """Return the first supported defect for an adapter's refusal, if any."""
    defects = scope_violations(case, port=port)
    return defects[0] if defects else None

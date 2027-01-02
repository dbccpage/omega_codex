"""Dependency-free finite cochain demo with an optional source cross-check.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping, Optional

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoCase, DemoReport
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.ports import SourceLoaderPort
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demo_support import (
    _descriptor,
    _report_from_cases,
    default_source_loader,
)


def _native_coboundary(
    edges: list[tuple[str, str]],
    potential: Mapping[str, Fraction],
) -> dict[tuple[str, str], Fraction]:
    return {(tail, head): potential[head] - potential[tail] for tail, head in edges}


def demo_omega(loader: Optional[SourceLoaderPort] = None) -> Result[DemoReport, Refusal]:
    """Run a dependency-free finite cochain fixture and optionally cross-check source code."""

    found = _descriptor("omega")
    if found.is_err:
        return Err(found.unwrap_err())
    descriptor = found.unwrap()
    active = default_source_loader() if loader is None else loader
    loaded = active(descriptor)
    edges = [("a", "b"), ("b", "c"), ("a", "c")]
    potential = {"a": Fraction(0), "b": Fraction(2), "c": Fraction(5)}
    cochain = _native_coboundary(edges, potential)
    face_coboundary = cochain[("b", "c")] - cochain[("a", "c")] + cochain[("a", "b")]
    outcome: dict[str, Any] = {
        "native_fixture": {
            "potential": potential,
            "cochain": cochain,
            "face_coboundary": face_coboundary,
            "nilpotency_on_fixture": face_coboundary == 0,
        },
        "source_cross_check": "NOT_RUN",
    }
    notes = [
        "The native fixture mirrors the documented finite d0/d1 formulas using exact rationals.",
    ]
    if loaded.available and loaded.module is not None:
        try:
            carrier = loaded.module.SimplicialCarrier(
                vertices=["a", "b", "c"],
                edges=edges,
                faces=[("a", "b", "c")],
            )
            source_ok = loaded.module.CohomologicalEngine.verify_nilpotency(
                carrier,
                {key: float(value) for key, value in potential.items()},
            )
            outcome["source_cross_check"] = bool(source_ok)
        except Exception as exc:
            outcome["source_cross_check"] = "ERROR"
            outcome["source_cross_check_error"] = "{0}: {1}".format(type(exc).__name__, str(exc))
    else:
        notes.append(
            "The reference module is optional here because this checkout's runtime may lack numpy."
        )
    report = _report_from_cases(
        "omega",
        "Omega Engine finite cochain fixture",
        descriptor,
        loaded,
        "An exact finite triangle calculation; optional source cross-check only when its runtime dependency is present.",
        (
            DemoCase(
                "triangle-nilpotency",
                "The fixed d1(d0(phi)) calculation equals zero in exact rational arithmetic.",
                outcome,
            ),
        ),
        notes,
    )
    return Ok(report)


__all__ = ["demo_omega"]

"""Integration tape, structural lift, and descent demos.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction
from typing import Any, Iterable, Optional

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoCase, DemoReport
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.ports import SourceLoaderPort
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demo_support import _dataclass_outcome, _run_loaded


def demo_integration_tape(
    loader: Optional[SourceLoaderPort] = None,
) -> Result[DemoReport, Refusal]:
    """Append a short DDA trace and verify its local hash chain."""

    def build(module: Any) -> Iterable[DemoCase]:
        tape = module.ExecutionTape("OMEGA_DDA_DEMO_ROOT")
        entries = (
            tape.append("E", {"case": "exact-triangle", "success": True}),
            tape.append("R", {"case": "retained-circulation", "status": "RESIDUAL_RETAINED"}),
            tape.append("M", {"case": "unwitnessed", "status": "MUTATION_BLOCKED"}),
        )
        return (
            DemoCase(
                "three-entry-trace",
                "The fixed entries retain their hash-chain relationship under verification.",
                {
                    "integrity": tape.verify_integrity(),
                    "latest_hash": tape.latest_hash,
                    "entries": [asdict(entry) for entry in entries],
                },
            ),
        )

    return _run_loaded(
        "I",
        "DDA integration tape",
        "I",
        "A local tamper-evident trace over three fixed payloads; no external ledger is contacted.",
        build,
        ("Hash-chain integrity is an implementation property of this trace, not provenance of a paper.",),
        loader,
    )


def demo_structural_lift(
    loader: Optional[SourceLoaderPort] = None,
) -> Result[DemoReport, Refusal]:
    """Exercise one licensed and one rejected finite dimension lift."""

    def build(module: Any) -> Iterable[DemoCase]:
        lifter = module.StructuralLifter({"demo-license"})
        accepted = lifter.lift(
            [Fraction(2), Fraction(-1)],
            added_dims=2,
            license_id="demo-license",
        )
        rejected = lifter.lift(
            [Fraction(2), Fraction(-1)],
            added_dims=2,
            license_id="not-present",
        )
        return (
            DemoCase(
                "licensed-lift",
                "A fixture token present in the declared local set permits the lift.",
                _dataclass_outcome(accepted, success=accepted.success),
            ),
            DemoCase(
                "unlicensed-near-miss",
                "A token outside that local set is refused and preserves the original vector.",
                _dataclass_outcome(rejected, success=rejected.success),
            ),
        )

    return _run_loaded(
        "Lambda",
        "DDA structural lift",
        "Lambda",
        "A finite vector embedding under a fixture-local license set only.",
        build,
        loader=loader,
    )


def demo_descent(loader: Optional[SourceLoaderPort] = None) -> Result[DemoReport, Refusal]:
    """Record explicit tail loss from one finite vector projection."""

    def build(module: Any) -> Iterable[DemoCase]:
        lossful = module.DescentProjector(2).descend([Fraction(4), Fraction(-1), Fraction(3)])
        lossless = module.DescentProjector(2).descend([Fraction(4), Fraction(-1), Fraction(0)])
        return (
            DemoCase(
                "loss-recorded",
                "Discarded coordinates remain explicit as a finite loss ledger.",
                _dataclass_outcome(lossful, status=lossful.status),
            ),
            DemoCase(
                "zero-tail",
                "A zero discarded tail is reported as lossless for this vector and target dimension.",
                _dataclass_outcome(lossless, status=lossless.status),
            ),
        )

    return _run_loaded(
        "D",
        "DDA descent",
        "D",
        "Exact rational projection of two supplied vectors to two coordinates.",
        build,
        loader=loader,
    )


__all__ = ["demo_descent", "demo_integration_tape", "demo_structural_lift"]

"""M14 — Routing axis pinned on every cell + the GTLA-T53 lift-licensing gate (OD-2).

THEORETICAL MINIMUM
  INVARIANT  licensed_lift_certificate is load-bearing on the EXTENSION axis:
             survivor unlicensed -> ExtensionRequested, licensed ->
             LicensedLift; open obstruction licensed -> LicensedLift; and
             GTLA-T53 (LiftLicensed <=> Open_n) makes a license claim over
             Phi1 = 0 a typed refusal. Routing comes from the witnessed class
             (SVIII front table); meta flags override ROUTING only.
  BREAK      Pre-repair OD-2: both license arms returned RequiresLift — the
             parameter was dead; a license over ExactRepair was silently
             ignored.
  WITNESS    verdict.extension differs between licensed/unlicensed on the
             survivor cell; LIFT_LICENSE_WITHOUT_OPEN_OBSTRUCTION token.
  MUTATION   Collapse the survivor license branch to a single arm
             (unlicensed for both) -> the licensed-survivor row goes red.

AuthorityEffect: None throughout.
"""

from __future__ import annotations

import pytest

from omega_discrete_deformation_algebra.types import (
    CohomologicalStatus,
    ExtensionStatus,
    RoutingTerminal,
)
from omega_terminalizers import TerminalizerRefusal, classify_phi_gamma


class TestLicenseGateMatrix:
    """Extension axis over every (cell, license) pair; routing pinned each cell."""

    @pytest.mark.parametrize(
        (
            "phi1",
            "gamma2",
            "licensed",
            "expected_coh",
            "expected_routing",
            "expected_ext",
        ),
        [
            # ExactRepair: license refusal is tested separately below.
            (
                0,
                0,
                False,
                CohomologicalStatus.ExactRepair,
                RoutingTerminal.CheckPassed,
                ExtensionStatus.NoExtensionNeeded,
            ),
            # ClosedSurvivor: THE license distinction (dead in OD-2).
            (
                1,
                0,
                False,
                CohomologicalStatus.ClosedSurvivor,
                RoutingTerminal.RequiresLift,
                ExtensionStatus.ExtensionRequested,
            ),
            (
                1,
                0,
                True,
                CohomologicalStatus.ClosedSurvivor,
                RoutingTerminal.RequiresLift,
                ExtensionStatus.LicensedLift,
            ),
            # ActiveClosureFailure: T53 licenses lifts exactly over OPEN
            # obstructions; routing stays Repair either way.
            (
                1,
                1,
                False,
                CohomologicalStatus.ActiveClosureFailure,
                RoutingTerminal.Repair,
                ExtensionStatus.NoExtensionNeeded,
            ),
            (
                1,
                1,
                True,
                CohomologicalStatus.ActiveClosureFailure,
                RoutingTerminal.Repair,
                ExtensionStatus.LicensedLift,
            ),
        ],
    )
    def test_extension_and_routing_cell(
        self, phi1, gamma2, licensed, expected_coh, expected_routing, expected_ext
    ) -> None:
        verdict = classify_phi_gamma(phi1, gamma2, licensed_lift_certificate=licensed)
        assert verdict.cohomological is expected_coh
        assert verdict.routing is expected_routing
        assert verdict.extension is expected_ext

    def test_license_arms_differ_on_the_survivor_cell(self) -> None:
        # The OD-2 kill shot: the parameter must be observable.
        unlicensed = classify_phi_gamma(1, 0, licensed_lift_certificate=False)
        licensed = classify_phi_gamma(1, 0, licensed_lift_certificate=True)
        assert unlicensed.extension is not licensed.extension

    def test_license_over_exact_repair_refuses_typed(self) -> None:
        # GTLA-T53: LiftLicensed(omega) <=> Open_n(w); Phi1 = 0 has no open
        # obstruction to license over. Never silently ignored.
        with pytest.raises(
            TerminalizerRefusal, match="LIFT_LICENSE_WITHOUT_OPEN_OBSTRUCTION"
        ) as excinfo:
            classify_phi_gamma(0, 0, licensed_lift_certificate=True)
        assert excinfo.value.token == "LIFT_LICENSE_WITHOUT_OPEN_OBSTRUCTION"


class TestMetaFlagsRerouteRoutingOnly:
    @pytest.mark.parametrize(
        ("phi1", "gamma2", "expected_coh"),
        [
            (0, 0, CohomologicalStatus.ExactRepair),
            (1, 0, CohomologicalStatus.ClosedSurvivor),
            (1, 1, CohomologicalStatus.ActiveClosureFailure),
        ],
    )
    def test_refused_flag_reroutes_to_refusal_without_touching_cohomology(
        self, phi1, gamma2, expected_coh
    ) -> None:
        verdict = classify_phi_gamma(phi1, gamma2, refused=True)
        assert verdict.routing is RoutingTerminal.Refusal
        assert verdict.cohomological is expected_coh

    def test_no_rule_flag_reroutes_to_no_rule(self) -> None:
        verdict = classify_phi_gamma(1, 1, no_rule=True)
        assert verdict.routing is RoutingTerminal.NoRule
        assert verdict.cohomological is CohomologicalStatus.ActiveClosureFailure

    def test_refused_takes_priority_over_no_rule(self) -> None:
        verdict = classify_phi_gamma(1, 1, refused=True, no_rule=True)
        assert verdict.routing is RoutingTerminal.Refusal

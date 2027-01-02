"""Regression tests for deterministic claim custody (R08).

Uses the TR-010 -> TR-012 -> TR-025 sequence as the primary regression fixture.
"""
from __future__ import annotations

import unittest

from omega_engine_nano.code.claims import (
    ClaimLedger,
    ClaimResurrectionError,
    ClaimState,
)


class ClaimCustodyTests(unittest.TestCase):
    def test_tr010_tr012_tr025_blocks_superseded_resurrection(self) -> None:
        ledger = ClaimLedger()
        tr010_claim = (
            "Demonstrated absence requires retaining a witnessed obstruction pair "
            "x,y with p(x)=p(y) and d(x)!=d(y)."
        )
        ledger.propose("CLM-ABS-001", tr010_claim, "TR-010")
        ledger.challenge(
            "CLM-ABS-001",
            "If there is no obstruction, no obstruction pair can exist; absence requires "
            "an exhaustion or symbolic certificate instead.",
            "TR-012",
        )
        retired, repaired = ledger.supersede(
            "CLM-ABS-001",
            "CLM-ABS-002",
            "Evidence(p,d) is a sum type: Witness(x,y,h) | AbsenceCertificate(pi) | Unknown. "
            "An absence certificate does not require an obstruction witness pair.",
            "TR-012",
            repair_evidence="TR-012 logical correction to TR-010",
            verification_scope="logical_schema_check",
            obligations=("formalize_absence_certificate_in_lean",),
        )
        self.assertEqual(retired.state, ClaimState.SUPERSEDED)
        self.assertEqual(retired.superseded_by, "CLM-ABS-002")
        self.assertEqual(repaired.state, ClaimState.REPAIRED)
        self.assertEqual(repaired.revision, 2)

        # TR-025 must be refused if it re-asserts the superseded TR-010 claim.
        with self.assertRaises(ClaimResurrectionError):
            ledger.assert_synthesis_consistent([tr010_claim], "TR-025")

        # Proposing the same superseded claim again without explicit justification is refused.
        with self.assertRaises(ClaimResurrectionError):
            ledger.propose("CLM-ABS-003", tr010_claim, "TR-025")

        # Active claims exclude superseded ones.
        self.assertEqual([c.claim_id for c in ledger.active_claims()], ["CLM-ABS-002"])
        self.assertEqual([c.claim_id for c in ledger.superseded_claims()], ["CLM-ABS-001"])

    def test_eligibility_requires_checked_and_no_open_obligations(self) -> None:
        ledger = ClaimLedger()
        ledger.propose("CLM-1", "Finite countermodel holds.", "TR-003", obligations=("prove_general_case",))
        ledger.mark_checked("CLM-1", "finite_fixture_check")
        with self.assertRaisesRegex(ValueError, "unresolved obligations"):
            ledger.mark_eligible("CLM-1")

        ledger.propose("CLM-2", "Scoped check holds.", "TR-002")
        with self.assertRaisesRegex(ValueError, "must be checked"):
            ledger.mark_eligible("CLM-2")
        ledger.mark_checked("CLM-2", "finite_table_check")
        eligible = ledger.mark_eligible("CLM-2")
        self.assertEqual(eligible.state, ClaimState.ELIGIBLE)


if __name__ == "__main__":
    unittest.main()

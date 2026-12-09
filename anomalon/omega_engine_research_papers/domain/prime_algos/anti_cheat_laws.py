"""The Six Anti-Cheat Halting Laws of Algorithm Prime Triad."""

from __future__ import annotations


class AntiCheatViolation(Exception):
    """Raised when an operation violates an anti-cheat halting law."""
    pass


class AntiCheatHaltingLaws:
    """Enforces the six anti-cheat halting laws against degree/lift laundering."""

    @staticmethod
    def check_law_1_no_degree_laundering(
        current_degree: int,
        target_degree: int,
        has_higher_obligation: bool,
    ) -> None:
        if target_degree > current_degree and not has_higher_obligation:
            raise AntiCheatViolation(
                f"Anti-Cheat Law 1 Violation (No Degree Laundering): Cannot ascend from degree {current_degree} to {target_degree} without an exhibited higher obligation."
            )

    @staticmethod
    def check_law_2_no_lift_laundering(
        same_carrier_repair_possible: bool,
        attempting_lift: bool,
    ) -> None:
        if attempting_lift and same_carrier_repair_possible:
            raise AntiCheatViolation(
                "Anti-Cheat Law 2 Violation (No Lift Laundering): Cannot lift carrier when same-carrier repair exists."
            )

    @staticmethod
    def check_law_3_no_anomalon_evasion(
        is_stable_residual: bool,
        is_renamed_or_retried: bool,
    ) -> None:
        if is_stable_residual and is_renamed_or_retried:
            raise AntiCheatViolation(
                "Anti-Cheat Law 3 Violation (No Anomalon Evasion): Stable residual cannot be renamed or retried to evade terminal custody."
            )

    @staticmethod
    def check_law_4_old_skeleton_preservation(
        certified_data_dropped: bool,
        has_loss_ledger: bool,
    ) -> None:
        if certified_data_dropped and not has_loss_ledger:
            raise AntiCheatViolation(
                "Anti-Cheat Law 4 Violation (Old-Skeleton Preservation): Dropping certified skeleton data requires an audited LossLedger."
            )

    @staticmethod
    def check_law_5_detector_revalidation(
        degree_ascended: bool,
        detector_revalidated: bool,
    ) -> None:
        if degree_ascended and not detector_revalidated:
            raise AntiCheatViolation(
                "Anti-Cheat Law 5 Violation (Detector Revalidation): Repacketization at higher degree requires explicit detector revalidation."
            )

    @staticmethod
    def check_law_6_first_unresolved_honesty(
        first_unresolved_degree: int,
        asserted_claim_degree: int,
        is_conditional: bool,
    ) -> None:
        if asserted_claim_degree > first_unresolved_degree and not is_conditional:
            raise AntiCheatViolation(
                f"Anti-Cheat Law 6 Violation (First-Unresolved-Degree Honesty): Claim at degree {asserted_claim_degree} above unresolved degree {first_unresolved_degree} must be declared conditional."
            )

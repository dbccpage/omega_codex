"""Algorithm Prime Triad Router and Six Anti-Cheat Halting Laws.

AuthorityEffect: None; exact constructive router mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
import json
from typing import Any, Sequence

from ..core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction, require_int


class TerminalControlState(str, Enum):
    """Terminal control states for Prime Triad router."""
    COMPLETED = "COMPLETED"
    HALTED_CURVATURE = "HALTED_CURVATURE"
    HALTED_FUEL = "HALTED_FUEL"
    HALTED_LOOP = "HALTED_LOOP"
    HALTED_LOSS = "HALTED_LOSS"
    REFUSED_AUTHORITY = "REFUSED_AUTHORITY"
    HALTED_UNPAID = "HALTED_UNPAID"


@dataclass(frozen=True)
class LossLedger:
    """Immutable loss ledger tracking fiber shedding and discarded distinctions."""
    discarded_fiber_dim: int
    unobserved_distinctions: int
    entropy_shed: Fraction
    total_curvature: Fraction


@dataclass(frozen=True)
class PrimeTriadReceipt:
    """Execution receipt for packet routing across discrete posets."""
    path: tuple[tuple[str, str], ...]
    final_state: TerminalControlState
    loss_ledger: LossLedger
    fuel_used: int
    total_curvature: Fraction
    receipt_digest: str


class PrimeTriadRouter:
    """Operational router enforcing Prime 000, 001, and the Six Anti-Cheat Laws of Prime 002."""

    def __init__(self) -> None:
        pass

    def route_packet(
        self,
        packet: dict[str, Any],
        path: Sequence[tuple[str, str]],
        budgets: dict[str, Any],
    ) -> Outcome[PrimeTriadReceipt]:
        if not isinstance(packet, dict):
            return Refused(RefusalCode.INVALID_INPUT, "Packet must be a dict")
        if not isinstance(path, (list, tuple)):
            return Refused(RefusalCode.INVALID_INPUT, "Path must be a sequence of edges")

        # Law 5: Authority Laundering Rejection
        auth = packet.get("authority_effect", "None")
        if auth != "None" and auth != AuthorityEffect.NONE:
            receipt = PrimeTriadReceipt(
                path=tuple(path),
                final_state=TerminalControlState.REFUSED_AUTHORITY,
                loss_ledger=LossLedger(0, 0, Fraction(0, 1), Fraction(0, 1)),
                fuel_used=0,
                total_curvature=Fraction(0, 1),
                receipt_digest="",
            )
            return Refused(RefusalCode.SCOPE_VIOLATION, "Authority laundering rejected: AuthorityEffect must be None")

        # Law 6: Unpaid Interface Halt
        if packet.get("unpaid_interface", False):
            receipt = PrimeTriadReceipt(
                path=tuple(path),
                final_state=TerminalControlState.HALTED_UNPAID,
                loss_ledger=LossLedger(0, 0, Fraction(0, 1), Fraction(0, 1)),
                fuel_used=0,
                total_curvature=Fraction(0, 1),
                receipt_digest="",
            )
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Unpaid interface: missing receipt / certificate")

        # Shield parameter parsing against float and non-rational inputs (Bug 1D)
        try:
            max_fuel = require_int(budgets.get("max_fuel", 100), "max_fuel")
            max_curvature = require_fraction(budgets.get("max_curvature", Fraction(10, 1)), "max_curvature")
            max_loss = require_int(budgets.get("max_loss", 50), "max_loss")
            step_curv = require_fraction(packet.get("step_curvature", Fraction(1, 10)), "step_curv")
            step_dim = require_int(packet.get("step_loss_dim", 1), "step_loss_dim")
        except (TypeError, ValueError) as err:
            return Refused(RefusalCode.INVALID_INPUT, str(err))

        visited_nodes: list[str] = []
        fuel_used = 0
        total_curv = Fraction(0, 1)
        discarded_dim = 0
        unobserved = 0

        for edge_idx, edge in enumerate(path):
            if not isinstance(edge, (list, tuple)) or len(edge) != 2:
                return Refused(RefusalCode.INVALID_INPUT, f"Edge at index {edge_idx} must be a 2-tuple (u, v)")
            u, v = edge[0], edge[1]

            # Path continuity check: for edge i >= 1, verify u_i == v_{i-1} (Bug 1C)
            if edge_idx > 0:
                prev_v = path[edge_idx - 1][1]
                if u != prev_v:
                    return Refused(
                        RefusalCode.INVALID_INPUT,
                        f"Disconnected path transition from '{prev_v}' to '{u}'",
                    )

            fuel_used += 1

            # Law 2: Fuel Exhaustion
            if fuel_used > max_fuel:
                ledger = LossLedger(discarded_dim, unobserved, Fraction(discarded_dim, 1), total_curv)
                receipt = PrimeTriadReceipt(
                    path=tuple(path[:edge_idx]),
                    final_state=TerminalControlState.HALTED_FUEL,
                    loss_ledger=ledger,
                    fuel_used=fuel_used,
                    total_curvature=total_curv,
                    receipt_digest="",
                )
                return Refused(RefusalCode.BUDGET_EXHAUSTED, f"Energy / fuel budget exhausted ({fuel_used} > {max_fuel})")

            # Law 3: Loop Trap / Stuttering Detection
            # Immediate self-loop check: u == v (Bug 1A)
            if u == v:
                ledger = LossLedger(discarded_dim, unobserved, Fraction(discarded_dim, 1), total_curv)
                receipt = PrimeTriadReceipt(
                    path=tuple(path[:edge_idx]),
                    final_state=TerminalControlState.HALTED_LOOP,
                    loss_ledger=ledger,
                    fuel_used=fuel_used,
                    total_curvature=total_curv,
                    receipt_digest="",
                )
                return Refused(RefusalCode.NOT_RETAINED, f"Loop trap detected at node '{u}'")

            # Stuttering / cycle entry check: source u already visited
            if u in visited_nodes:
                ledger = LossLedger(discarded_dim, unobserved, Fraction(discarded_dim, 1), total_curv)
                receipt = PrimeTriadReceipt(
                    path=tuple(path[:edge_idx]),
                    final_state=TerminalControlState.HALTED_LOOP,
                    loss_ledger=ledger,
                    fuel_used=fuel_used,
                    total_curvature=total_curv,
                    receipt_digest="",
                )
                return Refused(RefusalCode.NOT_RETAINED, f"Loop trap detected at node '{u}'")

            # Final step check: destination v already visited in past steps (Bug 1B)
            if edge_idx == len(path) - 1 and v in visited_nodes:
                ledger = LossLedger(discarded_dim, unobserved, Fraction(discarded_dim, 1), total_curv)
                receipt = PrimeTriadReceipt(
                    path=tuple(path[:edge_idx]),
                    final_state=TerminalControlState.HALTED_LOOP,
                    loss_ledger=ledger,
                    fuel_used=fuel_used,
                    total_curvature=total_curv,
                    receipt_digest="",
                )
                return Refused(RefusalCode.NOT_RETAINED, f"Loop trap detected at node '{v}'")

            visited_nodes.append(u)

            # Edge curvature step
            total_curv += step_curv

            # Law 1: Curvature Budget Depletion
            if total_curv > max_curvature:
                ledger = LossLedger(discarded_dim, unobserved, Fraction(discarded_dim, 1), total_curv)
                receipt = PrimeTriadReceipt(
                    path=tuple(path[:edge_idx]),
                    final_state=TerminalControlState.HALTED_CURVATURE,
                    loss_ledger=ledger,
                    fuel_used=fuel_used,
                    total_curvature=total_curv,
                    receipt_digest="",
                )
                return Refused(RefusalCode.BUDGET_EXHAUSTED, f"Curvature budget depleted ({total_curv} > {max_curvature})")

            # Accumulate loss
            discarded_dim += step_dim
            unobserved += 1

            # Law 4: Loss Ledger Overflow
            if discarded_dim > max_loss:
                ledger = LossLedger(discarded_dim, unobserved, Fraction(discarded_dim, 1), total_curv)
                receipt = PrimeTriadReceipt(
                    path=tuple(path[:edge_idx]),
                    final_state=TerminalControlState.HALTED_LOSS,
                    loss_ledger=ledger,
                    fuel_used=fuel_used,
                    total_curvature=total_curv,
                    receipt_digest="",
                )
                return Refused(RefusalCode.BUDGET_EXHAUSTED, f"Loss ledger overflow ({discarded_dim} > {max_loss})")

        # Route completed successfully
        ledger = LossLedger(discarded_dim, unobserved, Fraction(discarded_dim, 1), total_curv)
        payload = {
            "path": [list(e) for e in path],
            "fuel_used": fuel_used,
            "total_curvature": str(total_curv),
            "discarded_dim": discarded_dim,
        }
        digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()

        return Accepted(PrimeTriadReceipt(
            path=tuple(path),
            final_state=TerminalControlState.COMPLETED,
            loss_ledger=ledger,
            fuel_used=fuel_used,
            total_curvature=total_curv,
            receipt_digest=digest,
        ))


def route_packet(
    packet: dict[str, Any],
    path: Sequence[tuple[str, str]],
    budgets: dict[str, Any],
) -> Outcome[PrimeTriadReceipt]:
    """Helper entry point for PrimeTriadRouter."""
    router = PrimeTriadRouter()
    return router.route_packet(packet, path, budgets)


class RelativeStatus(str, Enum):
    """Relative-status routing outcomes matching WitnessedDifference.Routing (TFQ-0698)."""
    SUPPORTED = "supported"
    REFUTED = "refuted"
    OUTSIDE_PROFILE = "outsideProfile"
    UNDETERMINED = "undetermined"


def route_relative_status(in_profile: bool, contradicted: bool, supported: bool) -> RelativeStatus:
    """Route relative status: outsideProfile when not in_profile; refuted only when in_profile and contradicted."""
    if not in_profile:
        return RelativeStatus.OUTSIDE_PROFILE
    if contradicted:
        return RelativeStatus.REFUTED
    if supported:
        return RelativeStatus.SUPPORTED
    return RelativeStatus.UNDETERMINED


def verify_relative_status_routing() -> Outcome[dict[str, Any]]:
    """Verify WitnessedDifference.Routing (TFQ-0698): outsideProfile != refuted and refuted requires inProfile."""
    outside_ok = all(
        route_relative_status(False, c, s) == RelativeStatus.OUTSIDE_PROFILE
        for c in (False, True)
        for s in (False, True)
    )
    refuted_requires_profile = all(
        in_p is True
        for in_p in (False, True)
        for c in (False, True)
        for s in (False, True)
        if route_relative_status(in_p, c, s) == RelativeStatus.REFUTED
    )
    if not outside_ok or not refuted_requires_profile:
        return Refused(RefusalCode.INVARIANT_VIOLATION, "RelativeStatus routing law violated")
    return Accepted({
        "outside_profile_ne_refuted": RelativeStatus.OUTSIDE_PROFILE != RelativeStatus.REFUTED,
        "outside_ok": outside_ok,
        "refuted_requires_profile": refuted_requires_profile,
    })


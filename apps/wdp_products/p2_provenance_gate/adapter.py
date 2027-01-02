"""P2 provenance-gated output layer.

No host action calls ``omega_wdp::measurement_packet::evaluate_quantum_measurement``.
That function does not own the Appendix G.5 product gate. This adapter does
not import the paper package and does not call a host action. AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal
from omega_engine_applications.wdp_products.p2_provenance_gate.contracts import OutputGate

MEASUREMENT_PACKET_OWNER = "omega_wdp::measurement_packet::evaluate_quantum_measurement"


def _unexposed(owner: str, record: object) -> TypedRefusal:
    return TypedRefusal(
        code="native_owner_unexposed",
        reason=(
            f"no host action calls {owner}; "
            f"record type {type(record).__name__} was not admitted; authority_effect=None"
        ),
        authority_effect="None",
    )


class WdpOutputGate:
    """OutputGate that names the unexposed measurement owner instead of emitting a claim."""

    def __init__(self, receipt_issuer: object | None = None) -> None:
        self.receipt_issuer = receipt_issuer

    def gate(self, claim_id: str, record: object) -> TypedRefusal:
        if not isinstance(claim_id, str) or not claim_id.strip():
            return TypedRefusal(
                code="invalid_input",
                reason="claim_id must be a non-empty string",
                authority_effect="None",
            )
        return _unexposed(MEASUREMENT_PACKET_OWNER, record)


def evaluate_pilot_p2_kill_conditions() -> TypedRefusal:
    """PROD-P2-KILL has no pass share until a host action calls the measurement owner."""
    refusal = WdpOutputGate().gate("PROD-P2-KILL", {"pilot": "p2"})
    if isinstance(refusal, TypedRefusal):
        return refusal
    return _unexposed(MEASUREMENT_PACKET_OWNER, {"pilot": "p2"})


_check_protocol: OutputGate = WdpOutputGate()

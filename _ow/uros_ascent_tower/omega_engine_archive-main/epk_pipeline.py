"""The hot path: input -> Symbol Game packet -> operator trace -> EPK -> certificate.

Every certificate is diagnostic: ``authority.is_auth`` is False unless a full
terminal proof exists (which the diagnostic path never produces). Works over LLM
text, density matrices/channels, and operator-generated repairs.
"""

from __future__ import annotations

from typing import List, Optional

from omega_epk.epk import PathTrace, compute_epk
from omega_mvp.fidelity import Packet, Seed, fidelity
from omega_mvp.models import (
    AuthorityBlock,
    EPKReport,
    EvidenceCeiling,
    OmegaCertificate,
    PacketStatus,
    QuantumReport,
    TerminalStatus,
)
from omega_mvp.operators import propose_operators
from omega_engines.quantum.quantum import validate_channel, validate_density
from omega_mvp.symbol_game import packetize

from omega_types.refusal import Refusal


def _authority() -> AuthorityBlock:
    # NON-NEGOTIABLE: no terminal proof in the diagnostic path => never authoritative.
    return AuthorityBlock(claimed=False, is_auth=False, reason="NoAuthorityTerminal")


def _packet_from_seed(seed: Seed, pkt) -> Packet:
    """Default identity compiler ``C``: emit a packet faithful to the seed.

    When the caller supplies a seed but no explicit packet, the diagnostic path
    compiles a trivially faithful packet (identity ``C(s)``) carrying the same
    fields. Callers asserting fidelity violations pass an explicit ``packet``.
    """
    return Packet(
        family=seed.family,
        instance=seed.instance,
        carrier=seed.carrier,
        constraints=seed.constraints,
        protected_boundary=seed.protected_boundary,
        terminal_target=seed.terminal_target,
        evidence_ceiling=seed.evidence_ceiling,
        oracle_policy=seed.oracle_policy,
        allowed_transforms=seed.allowed_transforms,
    )


def certify_text(
    content: str,
    *,
    input_id: str,
    kind: str = "text",
    source: str = "fixture",
    seed: Optional[Seed] = None,
    packet: Optional[Packet] = None,
) -> OmegaCertificate:
    pkt = packetize(content, kind=kind)
    # Optional fidelity stage (spine §1.4). A seed supplies a fidelity CLAIM;
    # absence of a seed is NOT a pass (no claim is made). A fidelity Refusal
    # downgrades the terminal status to RepairRequired without minting authority.
    term = pkt.terminal_status
    pstat = pkt.packet_status
    if seed is not None:
        fid_packet = packet if packet is not None else _packet_from_seed(seed, pkt)
        fid = fidelity(seed, fid_packet)
        if isinstance(fid, Refusal):
            term = TerminalStatus.REPAIR_REQUIRED
            pstat = PacketStatus.REPAIR_REQUIRED
            pkt.violations.append(f"fidelity:{fid.reason}")
    steps, _ = propose_operators(pkt.witnesses, before={"input_id": input_id})
    return OmegaCertificate(
        input_id=input_id,
        packet_status=pstat,
        terminal_status=term,
        evidence_ceiling=pkt.evidence_ceiling,
        operator_trace=steps,
        normal_form_claimed=False,
        local_compression_witness=None,
        epk=EPKReport(enabled=True),  # no composition to glue here
        qm=QuantumReport(violations=pkt.violations),
        authority=_authority(),
        source=source,
    )


def certify_density(
    rho,
    *,
    input_id: str,
    renormalization_licensed: bool = False,
    source: str = "fixture",
) -> OmegaCertificate:
    report = validate_density(rho)
    if report.density_matrix_valid:
        term, pstat, ceil = (
            TerminalStatus.QUANTUM_PACKET_VALID,
            PacketStatus.PACKETIZED,
            EvidenceCeiling.LOCAL_REPLAY,
        )
        witnesses = {}
    else:
        term, pstat, ceil = (
            TerminalStatus.QUANTUM_PACKET_INVALID,
            PacketStatus.REFUSED,
            EvidenceCeiling.SHAPE_ONLY,
        )
        # Do NOT silently renormalize. M by default; R only if explicitly licensed.
        witnesses = (
            {"has_residual_certificate": True}
            if renormalization_licensed
            else {"violates_integrity": True}
        )
    steps, _ = propose_operators(witnesses, before={"input_id": input_id})
    return OmegaCertificate(
        input_id=input_id,
        packet_status=pstat,
        terminal_status=term,
        evidence_ceiling=ceil,
        operator_trace=steps,
        epk=EPKReport(enabled=True),
        qm=report,
        authority=_authority(),
        source=source,
    )


def certify_channel(
    kraus: List, *, input_id: str, dim: Optional[int] = None, source: str = "fixture"
) -> OmegaCertificate:
    report = validate_channel(kraus, dim=dim)
    if report.channel_valid:
        term, pstat, ceil = (
            TerminalStatus.QUANTUM_CHANNEL_VALID,
            PacketStatus.PACKETIZED,
            EvidenceCeiling.LOCAL_REPLAY,
        )
        witnesses = {}
    else:
        term, pstat, ceil = (
            TerminalStatus.CHANNEL_REFUSED,
            PacketStatus.REFUSED,
            EvidenceCeiling.SHAPE_ONLY,
        )
        # Shape/structural errors are integrity (M); a completeness defect is
        # exposed as missing context (C).
        structural = any("shape" in v or "no_kraus" in v for v in report.violations)
        witnesses = (
            {"violates_integrity": True}
            if structural
            else {"has_context_declaration": True}
        )
    steps, _ = propose_operators(witnesses, before={"input_id": input_id})
    return OmegaCertificate(
        input_id=input_id,
        packet_status=pstat,
        terminal_status=term,
        evidence_ceiling=ceil,
        operator_trace=steps,
        epk=EPKReport(enabled=True),
        qm=report,
        authority=_authority(),
        source=source,
    )


def certify_epk(
    left: PathTrace,
    right: PathTrace,
    *,
    input_id: str,
    global_eval: Optional[int] = None,
    source: str = "fixture",
    **epk_kwargs,
) -> OmegaCertificate:
    epk = compute_epk(left, right, global_eval=global_eval, **epk_kwargs)
    d = epk.defects
    obstructed = any(
        abs(x or 0.0) > 1e-9
        for x in (d.delta_e, d.delta_p, d.delta_c, d.delta_r, d.delta_total)
    )
    if obstructed:
        term, pstat = (
            TerminalStatus.CANDIDATE_WITH_RESIDUAL,
            PacketStatus.REPAIR_REQUIRED,
        )
        # Composition obstruction -> expose context (C) then localize residual (R).
        witnesses = {"has_context_declaration": True, "has_residual_certificate": True}
    else:
        term, pstat = TerminalStatus.BOUNDARY_CHECKED, PacketStatus.PACKETIZED
        witnesses = {}
    steps, _ = propose_operators(witnesses, before={"input_id": input_id})
    return OmegaCertificate(
        input_id=input_id,
        packet_status=pstat,
        terminal_status=term,
        evidence_ceiling=EvidenceCeiling.LOCAL_REPLAY,
        operator_trace=steps,
        epk=epk,
        qm=QuantumReport(),
        authority=_authority(),
        source=source,
    )

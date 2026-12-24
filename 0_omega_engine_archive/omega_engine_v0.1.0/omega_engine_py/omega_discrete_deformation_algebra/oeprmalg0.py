"""M7 — Algorithm Prime 000 ordered slots with hard early-refusal gates."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple

from .dda import DdaTraceEngine
from .types import DdaLetter

# (1) Carrier (2) Primitive Difference (3) ZeroRel (4) Cochains
# (5) Quotient Q1 (6) Phi1/Gamma2 (7) Observer (8) Witnesses
# (9) Operator lifts (10) Routing (11) Terminalization (12) Literature
SLOT_ORDER: Tuple[str, ...] = (
    "carrier",
    "primitive_difference",
    "zero_rel",
    "cochain",
    "q1",
    "phi1_gamma2",
    "observer",
    "witnesses",
    "operator_lift",
    "routing",
    "terminalization",
    "literature",
)


@dataclass
class Oeprmalg0Packet:
    domain: str
    carrier: Optional[str] = None
    primitive_difference: Optional[str] = None
    zero_rel: Optional[str] = None
    justify_cochain: bool = False
    cochain_square_zero: bool = True
    phi1: Optional[float] = None
    gamma2: Optional[float] = None
    observer: Optional[str] = None
    witnesses: List[str] = field(default_factory=list)
    literature_note: Optional[str] = None


def run_oeprmalg0(packet: Oeprmalg0Packet) -> Dict[str, Any]:
    """Execute 12 steps; refuse step k if earlier required slots are missing."""
    trace = DdaTraceEngine(f"PRIME000_{packet.domain}")
    slots: Dict[str, Any] = {s: None for s in SLOT_ORDER}
    refused: Optional[str] = None
    steps: List[dict] = []

    def refuse(step: int, reason: str) -> None:
        nonlocal refused
        refused = reason
        trace.emit_step(
            DdaLetter.M,
            f"step{step}",
            "REFUSED",
            packet.domain,
            "NotComputed",
            "NotComputed",
            f"WIT_REFUSE_{step}",
            refusal_reason=reason,
        )
        steps.append({"step": step, "status": "REFUSED", "reason": reason})

    def ok(step: int, letter: DdaLetter, note: str, key: str, value: Any) -> None:
        slots[key] = value
        trace.emit_step(
            letter,
            f"step{step}_in",
            f"step{step}_out",
            packet.domain,
            "NotComputed",
            "NotComputed",
            f"WIT_{step}",
        )
        steps.append({"step": step, "status": "OK", "note": note})

    # 1 carrier
    if not packet.carrier:
        refuse(1, "MISSING_carrier")
    else:
        ok(1, DdaLetter.C, f"carrier={packet.carrier}", "carrier", packet.carrier)

    # 2 delta
    if refused is None:
        if not packet.primitive_difference:
            refuse(2, "MISSING_primitive_difference")
        else:
            ok(
                2,
                DdaLetter.I,
                f"δ={packet.primitive_difference}",
                "primitive_difference",
                packet.primitive_difference,
            )

    # 3 ZeroRel
    if refused is None:
        if not packet.zero_rel:
            refuse(3, "MISSING_zero_rel")
        else:
            ok(
                3,
                DdaLetter.I,
                f"ZeroRel={packet.zero_rel}",
                "zero_rel",
                packet.zero_rel,
            )

    # 4 cochain only if justified
    if refused is None:
        if not packet.justify_cochain:
            refuse(4, "MISSING_unjustified_cochain")
        elif not packet.cochain_square_zero:
            refuse(4, "COCHAIN_NOT_SQUARE_ZERO")
        else:
            ok(4, DdaLetter.C, "C• square-zero ok", "cochain", True)

    # 5 Q1
    if refused is None and slots["cochain"]:
        ok(5, DdaLetter.R, "Q¹ residual class", "q1", "declared")

    # 6 Phi/Gamma
    if refused is None and slots["q1"] is not None:
        ok(
            6,
            DdaLetter.R,
            f"Φ₁={packet.phi1} Γ₂={packet.gamma2}",
            "phi1_gamma2",
            {"phi1": packet.phi1, "gamma2": packet.gamma2},
        )

    # 7 observer
    if refused is None:
        if not packet.observer:
            refuse(7, "MISSING_observer")
        else:
            ok(
                7,
                DdaLetter.I,
                f"observer={packet.observer}",
                "observer",
                packet.observer,
            )

    # 8 witnesses
    if refused is None:
        if not packet.witnesses:
            refuse(8, "MISSING_witnesses")
        else:
            ok(
                8,
                DdaLetter.I,
                f"witnesses={len(packet.witnesses)}",
                "witnesses",
                packet.witnesses,
            )

    # 9 lift (optional skip with M if none)
    if refused is None:
        ok(9, DdaLetter.M, "no lift requested", "operator_lift", None)

    # 10 routing
    if refused is None:
        ok(10, DdaLetter.I, "route declared", "routing", "declared")

    # 11 terminalize
    if refused is None:
        ok(11, DdaLetter.T, "terminal", "terminalization", "T")
    else:
        if not trace.is_terminalized:
            trace.emit_step(
                DdaLetter.T,
                "REFUSED",
                "TERMINAL",
                packet.domain,
                "NotComputed",
                "NotComputed",
                "WIT_TERM",
            )
            steps.append({"step": 11, "status": "TERMINAL_AFTER_REFUSE"})

    # 12 literature only after terminal
    if refused is None and packet.literature_note:
        # Law 2 already terminalized; literature is post-hoc record, not tape mutation
        slots["literature"] = packet.literature_note
        steps.append({"step": 12, "status": "OK", "note": "literature_post_terminal"})
    elif refused is None:
        steps.append({"step": 12, "status": "SKIP", "note": "no literature"})

    return {
        "domain": packet.domain,
        "slots": slots,
        "steps": steps,
        "refused": refused,
        "dda_tape": trace.get_tape_string(),
        "authority_effect": "None",
        "terminalized": trace.is_terminalized,
    }

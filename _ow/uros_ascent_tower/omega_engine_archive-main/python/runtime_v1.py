"""Native Python Symbol Game runtime — ORCHESTRATOR / BETA only.

No unconditional solved=True. No global logging. Sparse typed traces only.
Pipelines may call this; this module must not call pipelines, runtimes, kernels, or OS.

PROD mechanical Φ₁ / packet fidelity / SpecializedLocal deciders live in Rust
``crates/omega_symbol_game``. Scores here are **prose-constraint diagnostics**
(not ExactPhi1, not cochain Γ₂). They must never be sold as GTLA seals or
Verified semantics for shape-only families.

AuthorityEffect: None. evidence_class: DiagnosticOnly.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from typing import Any, Mapping

from omega_hashes import blake3_hex
from omega_hashes.api import Blake3Hasher


class SymbolGameRefusalCode(str, Enum):
    EMPTY_REQUEST = "EMPTY_REQUEST"
    INVALID_INTENT = "INVALID_INTENT"
    PRIVACY_BOUNDARY = "PRIVACY_BOUNDARY"
    REPAIR_BUDGET = "REPAIR_BUDGET"
    UNSUPPORTED_VARIANT = "UNSUPPORTED_VARIANT"
    INTENT_MISMATCH = "INTENT_MISMATCH"


class SymbolGameTerminal(str, Enum):
    VERIFIED = "VERIFIED"
    NEEDS_REPAIR = "NEEDS_REPAIR"
    REFUSED = "REFUSED"
    PARTIAL = "PARTIAL"
    INVALID_COMPLEX = "INVALID_COMPLEX"


@dataclass(frozen=True, slots=True)
class SymbolGameRequestV1:
    schema_version: str
    prompt_text: str
    intent: str
    variant: str
    policy: Mapping[str, Any]
    max_repairs: int = 3
    retain_raw_text: bool = False

    def __post_init__(self) -> None:
        if self.schema_version != "omega.symbol_game_request.v1":
            raise ValueError("unsupported SymbolGameRequest schema")
        if self.max_repairs < 0:
            raise ValueError("max_repairs must be non-negative")


@dataclass(frozen=True, slots=True)
class SymbolGameTraceEventV1:
    stage: str
    code: str
    detail: str
    payload_blake3: str | None = None


@dataclass(frozen=True, slots=True)
class SymbolGameTraceV1:
    """Sparse typed trace — no global logging side effects."""

    events: tuple[SymbolGameTraceEventV1, ...]
    schema_version: str = "omega.symbol_game_trace.v1"

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "events": [
                {
                    "stage": e.stage,
                    "code": e.code,
                    "detail": e.detail,
                    "payload_blake3": e.payload_blake3,
                }
                for e in self.events
            ],
        }


@dataclass(frozen=True, slots=True)
class SymbolGameOutcomeV1:
    schema_version: str
    terminal: SymbolGameTerminal
    solved: bool
    refusal: SymbolGameRefusalCode | None
    improved_prompt_blake3: str | None
    improved_prompt: str | None
    phi1_exact: str
    gamma2_exact: str
    intent_match: bool
    trace: SymbolGameTraceV1
    authority_effect: str = "None"
    evidence_class: str = "DiagnosticOnly"
    obstruction_memory_ids: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "terminal": self.terminal.value,
            "solved": self.solved,
            "refusal": None if self.refusal is None else self.refusal.value,
            "improved_prompt_blake3": self.improved_prompt_blake3,
            "improved_prompt": self.improved_prompt,
            "phi1_exact": self.phi1_exact,
            "gamma2_exact": self.gamma2_exact,
            "intent_match": self.intent_match,
            "trace": self.trace.to_dict(),
            "authority_effect": self.authority_effect,
            "evidence_class": self.evidence_class,
            "obstruction_memory_ids": list(self.obstruction_memory_ids),
        }


@dataclass
class ObstructionMemoryV1:
    """Typed, versioned obstruction memory — guides routing, never grants correctness."""

    schema_version: str = "omega.symbol_game_obstruction_memory.v1"
    entries: dict[str, dict[str, Any]] = field(default_factory=dict)

    def remember(self, key: str, obstruction: Mapping[str, Any]) -> str:
        h = Blake3Hasher()
        h.update(self.schema_version.encode("utf-8"))
        h.update(key.encode("utf-8"))
        h.update(repr(sorted(obstruction.items())).encode("utf-8"))
        eid = h.hexdigest()
        self.entries[eid] = {
            "key": key,
            "obstruction": dict(obstruction),
            "memory_id": eid,
            "authority_effect": "None",
            "grants_correctness": False,
        }
        return eid

    def guide_repairs(self, prompt_blake3: str) -> list[str]:
        """Return memory ids that may guide repairs — never mark solved."""
        return [
            mid
            for mid, e in sorted(self.entries.items())
            if e.get("key") == prompt_blake3
            or e.get("obstruction", {}).get("prompt_blake3") == prompt_blake3
        ]


def _prose_constraint_heuristic(text: str) -> tuple[Fraction, Fraction, bool]:
    """Prose-marker residual **heuristic** (NOT ExactPhi1 / NOT cochain Γ₂).

    Counts MUST / MUST NOT tensions for orchestrator beta routing only.
    Do not treat zeros as cochain landing or GTLA Certificate semantics.
    Real Φ₁: Rust ``ExpressivityProblem::phi1_landing`` / ``omega_functional``.
    """
    lines = [ln.strip() for ln in text.replace("\r\n", "\n").split("\n") if ln.strip()]
    must = sum(
        1
        for ln in lines
        if ln.casefold().startswith("must ") and "must not" not in ln.casefold()
    )
    must_not = sum(1 for ln in lines if "must not" in ln.casefold())
    tensions = 0
    for i in range(len(lines) - 1):
        a, b = lines[i].casefold(), lines[i + 1].casefold()
        if ("must not" in a or "never" in a) and ("must " in b or "always" in b):
            tensions += 1
    phi1 = Fraction(tensions + must_not, 1)
    unowned = sum(
        1
        for ln in lines
        if ln.casefold().startswith("must ") and "owner:" not in ln.casefold()
    )
    gamma2 = Fraction(unowned, max(1, must)) if must else Fraction(0, 1)
    intent_ok = tensions == 0
    return phi1, gamma2, intent_ok


def run_symbol_game_v1(
    request: SymbolGameRequestV1,
    *,
    memory: ObstructionMemoryV1 | None = None,
) -> SymbolGameOutcomeV1:
    """Route, repair, trace, and terminalize — no floating-point terminal decisions."""
    events: list[SymbolGameTraceEventV1] = []
    mem = memory or ObstructionMemoryV1()

    if not request.prompt_text.strip():
        events.append(
            SymbolGameTraceEventV1(
                "route", SymbolGameRefusalCode.EMPTY_REQUEST.value, "empty prompt"
            )
        )
        return SymbolGameOutcomeV1(
            schema_version="omega.symbol_game_outcome.v1",
            terminal=SymbolGameTerminal.REFUSED,
            solved=False,
            refusal=SymbolGameRefusalCode.EMPTY_REQUEST,
            improved_prompt_blake3=None,
            improved_prompt=None,
            phi1_exact="0",
            gamma2_exact="0",
            intent_match=False,
            trace=SymbolGameTraceV1(events=tuple(events)),
        )

    if request.variant not in {
        "structural",
        "code_rewrite",
        "default",
        "prompt_improve",
    }:
        events.append(
            SymbolGameTraceEventV1(
                "route",
                SymbolGameRefusalCode.UNSUPPORTED_VARIANT.value,
                f"variant={request.variant}",
            )
        )
        return SymbolGameOutcomeV1(
            schema_version="omega.symbol_game_outcome.v1",
            terminal=SymbolGameTerminal.REFUSED,
            solved=False,
            refusal=SymbolGameRefusalCode.UNSUPPORTED_VARIANT,
            improved_prompt_blake3=None,
            improved_prompt=None,
            phi1_exact="0",
            gamma2_exact="0",
            intent_match=False,
            trace=SymbolGameTraceV1(events=tuple(events)),
        )

    prompt_b3 = blake3_hex(request.prompt_text.encode("utf-8"))
    events.append(
        SymbolGameTraceEventV1(
            "route", "ACCEPTED", "request admitted", payload_blake3=prompt_b3
        )
    )

    phi1, gamma2, intent_ok = _prose_constraint_heuristic(request.prompt_text)
    events.append(
        SymbolGameTraceEventV1(
            "diagnose",
            "PROSE_HEURISTIC_PHI_GAMMA",
            f"diagnostic_only phi1={phi1} gamma2={gamma2} (not ExactPhi1)",
            payload_blake3=prompt_b3,
        )
    )

    improved = request.prompt_text
    repairs = 0
    mem_ids: list[str] = []
    while (phi1 > 0 or not intent_ok) and repairs < request.max_repairs:
        mid = mem.remember(
            prompt_b3,
            {
                "prompt_blake3": prompt_b3,
                "phi1": str(phi1),
                "gamma2": str(gamma2),
                "grants_correctness": False,
            },
        )
        mem_ids.append(mid)
        # Structural repair: explicit clarify wrapper (deterministic)
        improved = (
            "Clarified task (Symbol Game structural repair):\n"
            f"{improved.strip()}\n"
            "Constraints must be mutually consistent; resolve MUST vs MUST NOT conflicts explicitly.\n"
        )
        repairs += 1
        events.append(
            SymbolGameTraceEventV1(
                "repair",
                "STRUCTURAL",
                f"repair_index={repairs}",
                payload_blake3=blake3_hex(improved.encode("utf-8")),
            )
        )
        phi1, gamma2, intent_ok = _prose_constraint_heuristic(improved)

    if repairs >= request.max_repairs and (phi1 > 0 or not intent_ok):
        events.append(
            SymbolGameTraceEventV1("terminal", "REPAIR_BUDGET", "budget exhausted")
        )
        return SymbolGameOutcomeV1(
            schema_version="omega.symbol_game_outcome.v1",
            terminal=SymbolGameTerminal.NEEDS_REPAIR,
            solved=False,
            refusal=SymbolGameRefusalCode.REPAIR_BUDGET,
            improved_prompt_blake3=blake3_hex(improved.encode("utf-8")),
            improved_prompt=improved if request.retain_raw_text else None,
            phi1_exact=str(phi1),
            gamma2_exact=str(gamma2),
            intent_match=intent_ok,
            trace=SymbolGameTraceV1(events=tuple(events)),
            obstruction_memory_ids=tuple(mem_ids),
            evidence_class="DiagnosticOnly",
        )

    # Never emit VERIFIED from prose heuristics — that would sell DiagnosticOnly
    # as cochain/Certificate semantics. PARTIAL max; PROD seals are Rust-only.
    cleared = phi1 == 0 and intent_ok
    terminal = SymbolGameTerminal.PARTIAL
    events.append(
        SymbolGameTraceEventV1(
            "terminal",
            terminal.value,
            f"orchestrator_beta cleared_heuristic={cleared} phi1={phi1} gamma2={gamma2} "
            f"(not ExactPhi1; not GTLA seal)",
        )
    )
    return SymbolGameOutcomeV1(
        schema_version="omega.symbol_game_outcome.v1",
        terminal=terminal,
        solved=False,
        refusal=None,
        improved_prompt_blake3=blake3_hex(improved.encode("utf-8")),
        improved_prompt=improved if request.retain_raw_text else None,
        phi1_exact=str(phi1),
        gamma2_exact=str(gamma2),
        intent_match=intent_ok,
        trace=SymbolGameTraceV1(events=tuple(events)),
        obstruction_memory_ids=tuple(mem_ids),
        evidence_class="DiagnosticOnly",
    )


def solve_code_rewrite_packet(packet_id: str, code: str) -> dict[str, Any]:
    """Beta orchestrator path — not PROD code-rewrite fidelity.

    PROD: ``crates/omega_symbol_game::solve_code_rewrite_packet``.
    """
    req = SymbolGameRequestV1(
        schema_version="omega.symbol_game_request.v1",
        prompt_text=code,
        intent="code_rewrite",
        variant="code_rewrite",
        policy={"packet_id": packet_id},
        max_repairs=2,
        retain_raw_text=False,
    )
    out = run_symbol_game_v1(req)
    return {
        "packet_id": packet_id,
        "solved": out.solved,
        "terminal": out.terminal.value,
        "phi1_exact": out.phi1_exact,
        "gamma2_exact": out.gamma2_exact,
        "evidence_class": "DiagnosticOnly",
        "authority_effect": "None",
        "prod_path": "crates/omega_symbol_game::solve_code_rewrite_packet",
        "code_blake3": blake3_hex(code.encode("utf-8")),
        "trace": out.trace.to_dict(),
    }


__all__ = [
    "ObstructionMemoryV1",
    "SymbolGameOutcomeV1",
    "SymbolGameRefusalCode",
    "SymbolGameRequestV1",
    "SymbolGameTerminal",
    "SymbolGameTraceEventV1",
    "SymbolGameTraceV1",
    "run_symbol_game_v1",
    "solve_code_rewrite_packet",
]

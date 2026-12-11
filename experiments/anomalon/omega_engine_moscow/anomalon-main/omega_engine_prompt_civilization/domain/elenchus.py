"""Socratic Elenchus Bureau: Interrogation, Contradiction Extraction, and Flattery Defense.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Tuple

from omega_engine_operations.domain.rop.result import Err


@dataclass(frozen=True)
class ElenchusResult:
    """Outcome of Socratic Elenchus interrogation."""

    is_refused: bool
    status: str
    contradiction: str | None
    fitness_score: Fraction
    prime_rules_checked: Tuple[str, ...]

    def __post_init__(self) -> None:
        if isinstance(self.fitness_score, float):
            raise TypeError("Float fitness_score violates Zero-Float law; use Fraction")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.is_refused == other.is_refused
            and self.status == other.status
            and self.contradiction == other.contradiction
            and self.fitness_score == other.fitness_score
            and self.prime_rules_checked == other.prime_rules_checked
        )


class SocraticElenchusBureau:
    """Interrogation bureau delegating PRIME_00–PRIME_09 checks to sovereign Rust runtime.

    AuthorityEffect: None.
    """

    PRIME_RULES = tuple(f"PRIME_0{i}" for i in range(10))
    CHUNK_SIZE = 30_000
    CHUNK_OVERLAP = 500

    def __init__(self, host: Any | None = None) -> None:
        self._host = host

    def _interrogate_single(self, host: Any, text: str) -> ElenchusResult:
        reply = host.invoke_runtime(
            "prompt_civilization",
            {"operation": "interrogate", "content": text},
        )

        if isinstance(reply, Err):
            refusal = reply.error
            raise RuntimeError(f"{refusal.code}: {refusal.message}")

        dict_val = reply.value if hasattr(reply, "value") else reply
        if not dict_val.get("success"):
            raise RuntimeError(str(dict_val.get("error", "Native interrogation failed")))

        wire = dict_val.get("result")
        if not isinstance(wire, Mapping):
            raise ValueError(f"Invalid native result payload: {wire}")

        refusal = wire.get("refusal")
        if refusal is not None:
            if isinstance(refusal, Mapping):
                raise ValueError(f"{refusal.get('code')}: {refusal.get('message')}")
            raise ValueError(str(refusal))

        outcome = wire.get("outcome")
        if not isinstance(outcome, Mapping) or "value" not in outcome:
            raise ValueError(f"Invalid native outcome structure: {outcome}")

        val = outcome["value"]
        return ElenchusResult(
            is_refused=bool(val.get("is_refused")),
            status=str(val.get("status", "")),
            contradiction=val.get("contradiction"),
            fitness_score=Fraction(str(val.get("fitness_score", "1"))),
            prime_rules_checked=tuple(val.get("prime_rules_checked", self.PRIME_RULES)),
        )

    def interrogate(
        self, prompt_text: str, metadata: Mapping[str, Any] | None = None
    ) -> ElenchusResult:
        """Execute Socratic interrogation over candidate text via native Rust runtime."""
        from omega_engine_prompt_civilization.ffi import get_default_host

        host = self._host or get_default_host()
        if len(prompt_text) <= self.CHUNK_SIZE:
            return self._interrogate_single(host, prompt_text)

        step = self.CHUNK_SIZE - self.CHUNK_OVERLAP
        last_res: ElenchusResult | None = None
        for start in range(0, len(prompt_text), step):
            chunk = prompt_text[start : start + self.CHUNK_SIZE]
            res = self._interrogate_single(host, chunk)
            if res.is_refused:
                return res
            last_res = res

        assert last_res is not None
        return last_res


__all__ = [
    "ElenchusResult",
    "SocraticElenchusBureau",
]

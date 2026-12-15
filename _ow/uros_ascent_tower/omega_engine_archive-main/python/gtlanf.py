"""Finite GTLANF normalization interface.

Reference interpreter of the sealed Rust owner ``omega_pipelines::gtlanf``;
terminal is ``str`` here vs ``Outcome`` in Rust; parity is claimed ONLY for
the frozen golden fixtures.

The compatibility symbols ``L``, ``I``, and ``T`` name normalization,
marker-forgetting, and their finite composition. The implementation proves no
adjunction, reflector, monad, or universal property. Payload implementations
supply any determinism and idempotence laws; Python's protocols do not establish
them. The publication's executable idempotence and fixed-point claim is limited
to the frozen nine-cell fixture. The wrapper carries the terminal class through
unchanged.

Sealing (gap G5): [`GtlaNf`] mirrors the Rust owner's private-field discipline
via the sentinel-key pattern shared with ``omega_replay.DescentWitness`` —
direct construction raises ``TypeError``; the intended constructor is
[`normalize_l`]. The seal is BEST-EFFORT (Inspector M18): Python has no private
fields, so a determined caller can still reach the name-mangled class key. It
blocks casual/accidental construction and makes forgery loud in review; it is
not an unforgeability guarantee (the Rust owner's private fields are the
enforced boundary).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Generic, Protocol, TypeVar

P = TypeVar("P")


class Normalize(Protocol[P]):
    """Caller-supplied interface; determinism and idempotence are assumptions."""

    def normalize(self: P) -> P: ...

    def is_normal(self: P) -> bool: ...


@dataclass
class FinClaim(Generic[P]):
    """``FinClaim_∂``: terminalized finite claim + normalizable payload."""

    terminal: str
    payload: P


class GtlaNf(Generic[P]):
    """Marker returned by ``normalize_l``; supplied laws justify normality.

    SEALED, best-effort (mirrors the private fields of the Rust owner, which
    are the enforced boundary): calling ``GtlaNf(...)`` directly raises
    ``TypeError``. The key is name-mangled, so the seal blocks casual
    construction and makes forgery loud; Python cannot make it unforgeable.
    Instances are immutable; ``terminal`` and ``payload`` are read-only
    attributes.
    """

    __slots__ = ("terminal", "payload")

    __sealed_key: Any = object()  # name-mangled; best-effort seal (M18)

    def __init__(self, key: object, terminal: str, payload: P) -> None:
        if key is not GtlaNf.__sealed_key:
            raise TypeError("GtlaNf construction is sealed; use normalize_l()")
        object.__setattr__(self, "terminal", terminal)
        object.__setattr__(self, "payload", payload)

    @classmethod
    def _seal(cls, terminal: str, payload: P) -> "GtlaNf[P]":
        """Internal constructor for :func:`normalize_l` (carries the key)."""
        return cls(cls.__sealed_key, terminal, payload)

    def __setattr__(self, name: str, value: Any) -> None:
        raise AttributeError("GtlaNf is immutable (sealed normal-form marker)")

    def __delattr__(self, name: str) -> None:
        raise AttributeError("GtlaNf is immutable (sealed normal-form marker)")

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, GtlaNf):
            return NotImplemented
        return self.terminal == other.terminal and self.payload == other.payload

    def __hash__(self) -> int:
        return hash((self.terminal, self.payload))

    def __repr__(self) -> str:
        return f"GtlaNf(terminal={self.terminal!r}, payload={self.payload!r})"


def normalize_l(claim: FinClaim[P]) -> GtlaNf[P]:
    """Invoke an available payload normalizer and preserve its terminal exactly."""
    payload = claim.payload
    if hasattr(payload, "normalize"):
        payload = payload.normalize()  # type: ignore[attr-defined]
    return GtlaNf._seal(claim.terminal, payload)


def include_i(nf: GtlaNf[P]) -> FinClaim[P]:
    """Forget the normal-form marker without changing payload or terminal."""
    return FinClaim(terminal=nf.terminal, payload=nf.payload)


def complete_t(claim: FinClaim[P]) -> FinClaim[P]:
    """Run normalize-and-forget; claimed laws remain caller obligations."""
    return include_i(normalize_l(claim))


def is_fixed(claim: FinClaim[P]) -> bool:
    """Evaluate the payload predicate or the local equality fallback.

    This function does not prove a fixed-point law for arbitrary payload
    implementations. A payload with no ``normalize`` is carried through ``T``
    unchanged and the fallback returns ``True``.
    """
    payload = claim.payload
    if hasattr(payload, "is_normal"):
        return bool(payload.is_normal())
    if hasattr(payload, "normalize"):
        return payload.normalize() == payload  # type: ignore[attr-defined]
    return True


__all__ = [
    "Normalize",
    "FinClaim",
    "GtlaNf",
    "normalize_l",
    "include_i",
    "complete_t",
    "is_fixed",
]

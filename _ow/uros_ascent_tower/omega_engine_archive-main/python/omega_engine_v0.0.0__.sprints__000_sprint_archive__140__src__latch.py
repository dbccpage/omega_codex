"""
Tier 0 — Latch: profunctor measurement over Bedrock.

A Latch is a pure function ``A → M`` equipped with ``dimap`` and
``compose`` (via ``then``).  Its output is a ``Score`` living in an
idempotent semiring ``(⊕ = max, ⊗ = min)`` clamped to [0, 1].

Morphism Mandate satisfied:
    dimap(id, id) ≡ id              (identity)
    dimap(f, g) . dimap(h, k) ≡ dimap(h∘f, g∘k)  (composition)

Built-in latches:
    size_le(name, ledger) — ``len(b) ≤ limit``
    equals(name, ledger)  — ``b == expected``
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Generic, TypeVar

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger

A = TypeVar("A")
B = TypeVar("B")
M = TypeVar("M")
N = TypeVar("N")


# ---------------------------------------------------------------------------
# Score — idempotent semiring [max, min] over [0, 1]
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Score:
    """Measurement result in [0, 1].

    Semiring operations:
        ⊕ (additive / ``|``) = max  (optimistic merge)
        ⊗ (multiplicative / ``&``) = min  (pessimistic merge)
    """

    v: float

    def __post_init__(self) -> None:
        object.__setattr__(self, "v", max(0.0, min(1.0, float(self.v))))

    # -- semiring -------------------------------------------------------
    def __or__(self, other: Score) -> Score:
        """⊕ = max."""
        return Score(max(self.v, other.v))

    def __and__(self, other: Score) -> Score:
        """⊗ = min."""
        return Score(min(self.v, other.v))

    # -- identities -----------------------------------------------------
    @staticmethod
    def one() -> Score:
        """Multiplicative identity (full pass)."""
        return Score(1.0)

    @staticmethod
    def zero() -> Score:
        """Additive identity (hard fail)."""
        return Score(0.0)

    # -- convenience ----------------------------------------------------
    @property
    def passed(self) -> bool:
        return self.v == 1.0

    def __repr__(self) -> str:
        return f"Score({self.v:.4f})"


# ---------------------------------------------------------------------------
# Latch — profunctor A → M
# ---------------------------------------------------------------------------

class Latch(Generic[A, M]):
    """A deterministic measurement: ``A → M``.

    Supports:
        dimap(l, r)  — contravariantly re-index input, covariantly map output.
        then(other, comb)  — parallel composition with a combiner.
        compose(other)     — sequential composition (Kleisli-style).
    """

    __slots__ = ("_measure",)

    def __init__(self, f: Callable[[A], M]) -> None:
        self._measure: Callable[[A], M] = f

    def measure(self, a: A) -> M:
        """Apply the measurement to *a*."""
        return self._measure(a)

    # -- profunctor (dimap) ---------------------------------------------
    def dimap(
        self,
        contra: Callable[[B], A],
        co: Callable[[M], N],
    ) -> Latch[B, N]:
        """``dimap(l, r) : Latch[A,M] → Latch[B,N]``."""
        inner = self._measure
        return Latch(lambda b: co(inner(contra(b))))

    # -- parallel composition -------------------------------------------
    def then(
        self,
        other: Latch[A, M],
        combine: Callable[[M, M], M],
    ) -> Latch[A, M]:
        """Run *self* and *other* on the same input, merge with *combine*."""
        f = self._measure
        g = other._measure
        return Latch(lambda a: combine(f(a), g(a)))

    # -- sequential (Kleisli) -------------------------------------------
    def compose(self, other: Latch[M, N]) -> Latch[A, N]:
        """``self >> other`` — feed the output of *self* into *other*."""
        f = self._measure
        g = other._measure
        return Latch(lambda a: g(f(a)))


# ---------------------------------------------------------------------------
# Built-in latches
# ---------------------------------------------------------------------------

def size_le(name: str, ledger: GenesisLedger) -> Latch[bytes, Score]:
    """Pass iff ``len(input) ≤ limit`` where limit is read from Bedrock."""
    raw = ledger.get(name).bytes.decode("utf-8")
    limit = int(raw.split("=")[-1])
    return Latch(lambda b: Score.one() if len(b) <= limit else Score.zero())


def equals(name: str, ledger: GenesisLedger) -> Latch[bytes, Score]:
    """Pass iff ``input == expected`` (value after '=' in the constant)."""
    rhs = ledger.get(name).bytes.split(b"=", 1)[-1]
    return Latch(lambda b: Score.one() if b == rhs else Score.zero())


def in_range(name: str, ledger: GenesisLedger) -> Latch[int, Score]:
    """Pass iff ``lo ≤ input ≤ hi`` parsed from ``NAME=lo..hi``."""
    raw = ledger.get(name).bytes.decode("utf-8").split("=")[-1]
    lo_s, hi_s = raw.split("..")
    lo, hi = int(lo_s), int(hi_s)
    return Latch(lambda n: Score.one() if lo <= n <= hi else Score.zero())

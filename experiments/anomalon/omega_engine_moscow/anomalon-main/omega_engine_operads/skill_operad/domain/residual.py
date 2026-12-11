from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple


@dataclass(frozen=True, init=False)
class Residual:
    """Monoid of open obligations and accumulated execution risk.

    absorb is associative; the unit is EMPTY. risk uses the tropical (max)
    convention. Legacy field names claims/unverified/risk_score are aliases.
    """

    _claims: Tuple[str, ...] = ()
    _unverified: Tuple[str, ...] = ()
    _risk: float = 0.0

    def __init__(
        self,
        claims: Sequence[str] = (),
        unverified: Sequence[str] = (),
        obligations: Sequence[str] = (),
        risk: float = 0.0,
        risk_score: float | None = None,
    ) -> None:
        merged_unv = tuple(unverified) if unverified else tuple(obligations)
        merged_claims = tuple(claims)
        if not merged_unv and obligations:
            merged_unv = tuple(obligations)
        effective_risk = float(risk_score if risk_score is not None else risk)
        object.__setattr__(self, "_claims", merged_claims)
        object.__setattr__(self, "_unverified", merged_unv)
        object.__setattr__(self, "_risk", effective_risk)

    @property
    def claims(self) -> Tuple[str, ...]:
        return self._claims

    @property
    def unverified(self) -> Tuple[str, ...]:
        return self._unverified

    @property
    def obligations(self) -> Tuple[str, ...]:
        return self._unverified

    @property
    def risk(self) -> float:
        return self._risk

    @property
    def risk_score(self) -> float:
        return self._risk

    @property
    def is_empty(self) -> bool:
        return not self._claims and (not self._unverified) and (self._risk == 0.0)

    def is_clean(self) -> bool:
        return self.is_empty

    def absorb(self, other: Residual) -> Residual:
        if other.is_empty:
            return self
        if self.is_empty:
            return other
        return Residual(
            claims=self._claims + other._claims,
            unverified=self._unverified + other._unverified,
            risk_score=max(self._risk, other._risk),
        )

    def __add__(self, other: Residual) -> Residual:
        return self.absorb(other)

    def discharge(self, obligation: str, evidence: str) -> Residual:
        new_unverified = tuple((o for o in self.obligations if o != obligation))
        if len(new_unverified) == len(self.obligations):
            return self
        return Residual(
            unverified=new_unverified,
            claims=self._claims + (f"discharged:{obligation}:{evidence}",),
            risk_score=0.0 if not new_unverified else self._risk,
        )

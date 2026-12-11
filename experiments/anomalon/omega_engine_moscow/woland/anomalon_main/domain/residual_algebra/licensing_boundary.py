"""
licensing_boundary.py
=====================

Licensing Boundary & Valuation Receipts (Role B and Stage 5/6 Gate).

Residual Honesty Invariants:
1. Φ₁ = 0 does NOT imply token without an ExactnessWitnessPackage.
2. Flow/framing/concession metrics are Observables only.
3. AuthorityEffect remains strictly "None" on all emitted tokens.
4. Float residual mass cannot be promoted to exact rational certificates.

AuthorityEffect: None. The receipt classes and the token proposal are decided
by ``omega_woland::residual_licensing`` through the ``woland_domain`` action;
this module shapes the request and keeps the receipt as a wire view.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple

from omega_engine_pfp.functional_boundary import require_rust_functional
from omega_engine_woland.domain.domain_laws import (
    WolandDomainError,
    domain_value,
    exact_text,
    optional_text,
)

from .residual_sorts import Residual1Cochain, ResidualSort


def _components(receipt: "ValuationReceipt") -> dict[str, str | None]:
    return {
        "phi_1": optional_text(receipt.phi_1),
        "gamma_2": optional_text(receipt.gamma_2),
        "phi_ret": optional_text(receipt.phi_ret),
        "phi_claim": optional_text(receipt.phi_claim),
    }


@dataclass(frozen=True)
class ValuationReceipt:
    """
    Role B Valuation Receipt emitted by ObstructionValuator.
    Pure evaluation of observed residual cochains.
    """

    residual_sort: ResidualSort
    phi_1: Fraction | None
    gamma_2: Fraction | None = Fraction(0)
    phi_ret: Fraction | None = Fraction(0)
    phi_claim: Fraction | None = Fraction(0)
    is_exact_rational: bool = False
    evidence_sha256: Optional[str] = None
    diagnostics: Dict[str, Any] = field(default_factory=dict)
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        for name in ("phi_1", "gamma_2", "phi_ret", "phi_claim"):
            value = getattr(self, name)
            if value is None or type(value) is Fraction:
                continue
            if type(value) is int:
                object.__setattr__(self, name, Fraction(value))
                continue
            raise WolandDomainError(
                "WOLAND_VALUATION_NOT_EXACT",
                f"{name} is {type(value).__name__}, not an exact rational",
            )

    @property
    def residual_norm_phi_1(self) -> Fraction | None:
        return self.phi_1

    @property
    def is_measured(self) -> bool:
        return all(value is not None for value in (
            self.phi_1, self.gamma_2, self.phi_ret, self.phi_claim,
        ))

    @classmethod
    def not_measured(cls, residual_sort: ResidualSort, *, code: str, reason: str) -> "ValuationReceipt":
        return cls(residual_sort, None, gamma_2=None, phi_ret=None, phi_claim=None,
            diagnostics={"refusal_code": code, "reason": reason})

    def _classes(self) -> Dict[str, bool]:
        return domain_value("valuation_classify", valuation=_components(self))

    @property
    def is_exact_coboundary(self) -> bool:
        return self._classes()["is_exact_coboundary"] is True

    def has_defects(self) -> bool:
        return self._classes()["has_defects"] is True

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        if not isinstance(other, ValuationReceipt):
            return False
        return (
            self.residual_sort == other.residual_sort
            and self.phi_1 == other.phi_1
            and self.gamma_2 == other.gamma_2
            and self.phi_ret == other.phi_ret
            and self.phi_claim == other.phi_claim
            and self.is_exact_rational == other.is_exact_rational
            and self.evidence_sha256 == other.evidence_sha256
            and self.authority_effect == other.authority_effect
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.residual_sort,
                self.phi_1,
                self.gamma_2,
                self.phi_ret,
                self.phi_claim,
                self.is_exact_rational,
                self.evidence_sha256,
                self.authority_effect,
            )
        )


class ObstructionValuator:
    """
    Role B Obstruction Valuator. Pure Functional:
    Evaluates Residual1Cochain into a ValuationReceipt. Never decides or commits.
    """

    @staticmethod
    def value_cochain(
        cochain: Residual1Cochain,
        *,
        gamma_2: Fraction = Fraction(0),
        phi_ret: Fraction = Fraction(0),
        phi_claim: Fraction = Fraction(0),
        is_exact_rational: bool = False,
    ) -> ValuationReceipt:
        require_rust_functional("ObstructionValuator.value_cochain")

    @staticmethod
    def value_cochains(
        cochains: Tuple[Residual1Cochain, ...] | List[Residual1Cochain],
    ) -> ValuationReceipt:
        require_rust_functional("ObstructionValuator.value_cochains")


class LicensingBoundary:
    """
    Licensing Boundary Gate (Stage 5–6 Waist).
    Enforces residual honesty before proposing transition tokens.
    """

    @staticmethod
    def propose_token(
        *,
        target_receipt: ValuationReceipt,
        witness_cochain: Optional[Residual1Cochain],
        expected_sha256: Optional[str] = None,
        authority_effect_ceiling: str = "None",
    ) -> Tuple[bool, Optional[str], Tuple[str, ...]]:
        """
        Proposes a residual_admissible_transition_token.

        Conditions for proposal:
          1. Target valuation Φ₁ == 0.0
          2. ExactnessWitnessPackage is present and confirmed exact (mass == 0.0 and no defects)
          3. When expected_sha256 is supplied, witness evidence_sha256 must match exactly.
          4. AuthorityEffect is strictly "None".

        Returns: (is_admissible, token_proposal_or_none, refusal_reasons)
        """
        witness = None
        if witness_cochain is not None:
            witness = {
                "residual_sort": witness_cochain.residual_sort,
                "mass": exact_text(witness_cochain.mass),
                "defect_count": len(witness_cochain.defects),
                "witness_text": [
                    item if isinstance(item, str) else None
                    for item in witness_cochain.witness_data
                ],
            }
        answer = domain_value(
            "licensing_propose",
            input={
                "target": _components(target_receipt),
                "witness": witness,
                "expected_sha256": expected_sha256,
                "authority_effect_ceiling": authority_effect_ceiling,
            },
        )
        return answer["admissible"] is True, answer["token"], tuple(answer["reasons"])

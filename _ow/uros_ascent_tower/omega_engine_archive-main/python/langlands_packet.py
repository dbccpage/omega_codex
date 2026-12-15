"""Local finite factor agreement check between representation packets.

This module performs a finite, single-prime local factor agreement check
between a Galois-side packet and an automorphic-side packet. It is a comparison
envelope only: it is NOT a proof of the global Langlands correspondence and
makes no number-theoretic claims beyond comparing the declared local data.
"""

from typing import Any, Dict, List
from omega_types.refusal import Refusal, Result


class LanglandsRefusal(Refusal):
    """Refusal for Langlands correspondence checks."""

    def __init__(self, reason: str, details: Any = None) -> None:
        super().__init__(f"LanglandsRefusal: {reason}", details)


class LocalFieldPacket:
    """Represents local field parameters (e.g., Q_p, conductor)."""

    def __init__(self, p: int, conductor: int) -> None:
        self.p = p
        self.conductor = conductor

    def __repr__(self) -> str:
        return f"LocalFieldPacket(p={self.p}, cond={self.conductor})"


class GaloisRepresentationPacket:
    """Represents a Galois representation (Galois side)."""

    def __init__(
        self, dimension: int, local_parameters: Dict[int, List[float]]
    ) -> None:
        self.dimension = dimension
        self.local_parameters = local_parameters

    def __repr__(self) -> str:
        return f"GaloisRepresentationPacket(dim={self.dimension})"


class AutomorphicRepresentationPacket:
    """Represents an automorphic representation (automorphic side)."""

    def __init__(
        self, group: str, conductor: int, local_factors: Dict[int, List[float]]
    ) -> None:
        self.group = group
        self.conductor = conductor
        self.local_factors = local_factors

    def __repr__(self) -> str:
        return f"AutomorphicRepresentationPacket(group={self.group!r}, cond={self.conductor})"


class HeckeEigenvaluePacket:
    """Represents Hecke eigenvalues associated with the automorphic representation."""

    def __init__(self, values: Dict[int, float]) -> None:
        self.values = values


class CorrespondenceWitness:
    """Witness certifying local factor matches between Galois and Automorphic sides."""

    def __init__(self, certificate: Any) -> None:
        self.certificate = certificate


class FunctorialTransferWitness:
    """Witness certifying functorial L-group transfer."""

    def __init__(
        self, source_group: str, target_group: str, transfer_cert: Any
    ) -> None:
        self.source_group = source_group
        self.target_group = target_group
        self.transfer_cert = transfer_cert


class LocalGlobalCompatibilityWitness:
    """Witness certifying compatibility at all primes dividing the conductor."""

    def __init__(self, compatible_primes: List[int]) -> None:
        self.compatible_primes = compatible_primes


class LanglandsPacket:
    """Local finite factor agreement envelope at a single prime.

    Compares the declared local data of a Galois-side and an automorphic-side
    packet at one prime. This is a finite local factor agreement check; it is
    NOT a proof of the global Langlands correspondence.
    """

    def __init__(
        self,
        galois: GaloisRepresentationPacket,
        automorphic: AutomorphicRepresentationPacket,
        field: LocalFieldPacket,
    ) -> None:
        self.galois = galois
        self.automorphic = automorphic
        self.field = field

    def verify_correspondence(
        self,
        witness: CorrespondenceWitness,
        compatibility: LocalGlobalCompatibilityWitness,
    ) -> Result[bool]:
        """Check local finite factor agreement at prime p, returning success or refusal.

        This is a finite, single-prime local factor agreement check. Returning
        a success means the declared local data agree at this prime; it does
        NOT certify the global Langlands correspondence.
        """
        p = self.field.p

        # 0. Cheap structural guards (no number theory).
        if self.galois.dimension <= 0:
            return LanglandsRefusal(
                "NonPositiveDimension",
                f"Galois representation dimension must be > 0, got {self.galois.dimension}",
            )

        # 1. Check local factors at prime p
        galois_params = self.galois.local_parameters.get(p)
        auto_params = self.automorphic.local_factors.get(p)

        if galois_params is None or auto_params is None:
            return LanglandsRefusal(
                "MissingLocalFactors",
                f"Missing parameters at prime {p}. Galois: {galois_params}, Automorphic: {auto_params}",
            )

        # Local factor vectors must match the declared dimension.
        dim = self.galois.dimension
        if len(galois_params) != dim or len(auto_params) != dim:
            return LanglandsRefusal(
                "LocalFactorDimensionMismatch",
                (
                    f"Local factor lengths must equal dimension {dim} at prime {p}: "
                    f"galois={len(galois_params)}, automorphic={len(auto_params)}"
                ),
            )

        if galois_params != auto_params:
            return LanglandsRefusal(
                "FactorMismatch",
                f"Local factors do not match at prime {p}: {galois_params} != {auto_params}",
            )

        # 2. Check local-global compatibility
        if p not in compatibility.compatible_primes:
            return LanglandsRefusal(
                "UndeclaredCompatibility",
                f"Local-global compatibility not certified at prime {p}",
            )

        # 3. Check witness certificate validity
        if not witness.certificate:
            return LanglandsRefusal(
                "InvalidCertificate", "Certificate is empty or invalid"
            )

        return True

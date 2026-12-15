"""
--- yaml
title: crystallization
file_name: crystallization.py
file_location: ~/anomalon/anomalon_kernel/domain/
status: Mature
invariance_level: Tier 3
logic_system: Heyting Algebra / DDD
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass

from anomalon_kernel.domain.invariants.heyting import Omega

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class UsageDensityConfig:
    """Configuration for crystallization thresholds.

    Defines the touch_count boundaries that trigger code generation and
    domain lifting.

    Attributes
    ----------
    prototype_threshold:
        Minimum touch_count required for a prototype to be tracked for
        crystallization. Prototypes below this threshold are ignored.
        Default: 10.
    mature_threshold:
        Touch count at which a tracked prototype is considered "mature" and
        becomes eligible for auto-lifting into a Sovereign Engine.
        Default: 100.
    crystalline_threshold:
        Touch count at which an engine is considered "crystalline" and may be
        hardcoded as a Tier-0 constant in Bedrock. Default: 1000.
    max_entropy:
        Maximum allowed entropy (relative tensor change) for @enforce_invariance
        gates. Default: 0.4.
    """

    prototype_threshold: int = 10
    mature_threshold: int = 100
    crystalline_threshold: int = 1000
    max_entropy: float = 0.4

    def __post_init__(self) -> None:
        if self.prototype_threshold <= 0:
            raise ValueError("prototype_threshold must be positive")
        if self.mature_threshold <= self.prototype_threshold:
            raise ValueError("mature_threshold must exceed prototype_threshold")
        if self.crystalline_threshold <= self.mature_threshold:
            raise ValueError("crystalline_threshold must exceed mature_threshold")
        if not 0.0 < self.max_entropy <= 1.0:
            raise ValueError("max_entropy must be in (0, 1]")


# ---------------------------------------------------------------------------
# Candidate tracking
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class AbstractionCandidate:
    """A prototype that has been identified as a candidate for lifting.

    The Watchdog scans Lambda touch metadata in the Event Spine and blob
    storage to identify functions/modules that have crossed the maturity
    threshold.

    Attributes
    ----------
    lambda_id:
        Identifier of the Lambda kernel or prototype (e.g., "Lambda_151",
        "news_scraper_alpha").
    touch_count:
        Current number of invocations or integration events.
    file_path:
        Source location/path hint for the prototype's code (e.g., absolute
        filesystem path, virtual path, or blob/URI identifier).
    module_name:
        Fully qualified Python module name (e.g., "anomalon_kernel.engines.news").
    current_status:
        One of "prototype", "mature", "crystalline" based on touch_count vs.
        thresholds.
    """

    lambda_id: str
    touch_count: int
    file_path: str
    module_name: str
    current_status: str

    def __post_init__(self) -> None:
        if self.touch_count < 0:
            raise ValueError("touch_count must be non-negative")
        if self.current_status not in {"prototype", "mature", "crystalline"}:
            raise ValueError(
                f"current_status must be prototype/mature/crystalline, "
                f"got {self.current_status!r}"
            )


# ---------------------------------------------------------------------------
# Truth assignment (Omega)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class TruthValue:
    """Omega truth assignment for a Lambda kernel or domain concept.

    The subobject classifier maps each Lambda to its verification status
    using a 4-element Heyting algebra: FALSE < UNKNOWN < INDETERMINATE < TRUE.

    The ``omega`` field is the formal Heyting algebra element.
    The ``omega_value`` string field is preserved for backwards compatibility
    with JSON serialization and existing consumers.

    Attributes
    ----------
    lambda_id:
        The Lambda kernel identifier.
    omega_value:
        Legacy string: "true", "false", "unknown", or "indeterminate".
    witness_count:
        Number of witness proofs that contributed to this assignment.
    confidence:
        Calibrated confidence in [0, 1].
    omega:
        The formal Heyting algebra element. Defaults from omega_value.
    """

    lambda_id: str
    omega_value: str
    witness_count: int
    confidence: float
    omega: Omega = Omega.UNKNOWN

    def __post_init__(self) -> None:
        if self.omega_value not in {"true", "false", "unknown", "indeterminate"}:
            raise ValueError(
                f"omega_value must be true/false/unknown/indeterminate, "
                f"got {self.omega_value!r}"
            )
        if self.witness_count < 0:
            raise ValueError("witness_count must be non-negative")
        if not 0.0 <= self.confidence <= 1.0:
            raise ValueError("confidence must be in [0, 1]")
        # Sync omega from omega_value if caller used legacy constructor
        expected_omega = Omega.from_string(self.omega_value)
        if self.omega == Omega.UNKNOWN and expected_omega != Omega.UNKNOWN:
            object.__setattr__(self, "omega", expected_omega)

    def meet(self, other: TruthValue) -> Omega:
        """Pessimistic merge of two truth assignments."""
        return self.omega.meet(other.omega)

    def join(self, other: TruthValue) -> Omega:
        """Optimistic merge of two truth assignments."""
        return self.omega.join(other.omega)


# ---------------------------------------------------------------------------
# Crystallization outcome
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class EvolutionOutcome:
    """Result of a crystallization/lifting operation.

    Returned by the Watchdog after it attempts to auto-generate a Sovereign
    Engine from a mature prototype.

    Attributes
    ----------
    candidate:
        The original candidate that was processed.
    lifted:
        Whether the lift succeeded (True) or was deferred (False).
    generated_files:
        List of absolute paths to files created by code generation (engine
        module, tests, domain VOs).
    error_message:
        If lifted=False, a human-readable explanation of why the lift was
        deferred or failed.
    """

    candidate: AbstractionCandidate
    lifted: bool
    generated_files: tuple[str, ...] = ()
    error_message: str = ""

    def __post_init__(self) -> None:
        if self.lifted and not self.generated_files:
            raise ValueError("lifted=True requires non-empty generated_files")
        if not self.lifted and not self.error_message:
            raise ValueError("lifted=False requires error_message")


# ---------------------------------------------------------------------------
# Exports
# ---------------------------------------------------------------------------

__all__ = [
    "AbstractionCandidate",
    "EvolutionOutcome",
    "TruthValue",
    "UsageDensityConfig",
]

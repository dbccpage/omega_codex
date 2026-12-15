"""
--- yaml
title: thermodynamic_gate
file_name: thermodynamic_gate.py
file_location: anomalon_kernel/application/engines/python/thermodynamic_gate.py
status: Liquid
invariance_level: Tier 7
logic_system: Thermodynamics / Free Energy Principle
substrate: Python 3.11+ (Sovereign Inversion Wrapper)
description: |
  Ω013: Thermodynamic Gate — Energy-Audited Execution.

  Fundamental Law: E_verify < E_execute.

  Before the Omega Engine commits resources to a task, this gate
  evaluates whether the task's "verification energy" (the cost of
  checking the result) is less than its "execution energy" (the cost
  of producing the result).

  If E_verify >= E_execute, the task is thermodynamically wasteful —
  it costs more to check than to do. This signals either:
    1. A trivial task (just do it, don't judge it)
    2. An adversarial probe (verification = execution = waste)

  This gate delegates to Rust (anomalon_core.calculate_kolmogorov_proxy,
  calculate_vfe) when available, with Python fallback.
---
"""

from __future__ import annotations

import logging
import math
import zlib
from dataclasses import dataclass, field
from enum import Enum
from typing import Optional

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Sovereign Inversion: Attempt Rust import
# ---------------------------------------------------------------------------

try:
    from anomalon_core import (
        calculate_kolmogorov_proxy as _rust_kappa,
        calculate_vfe as _rust_vfe,
    )
    _RUST_AVAILABLE = True
    logger.debug("Thermodynamic Gate: Rust core loaded.")
except ImportError:
    _RUST_AVAILABLE = False
    logger.debug("Thermodynamic Gate: Rust core not available. Using Python fallback.")


# ---------------------------------------------------------------------------
# Gate Verdicts
# ---------------------------------------------------------------------------

class GateVerdict(str, Enum):
    """Thermodynamic gate verdicts."""
    GO = "go"            # E_verify < E_execute: proceed
    HOLD = "hold"        # Marginal: proceed with caution
    REJECT = "reject"    # E_verify >= E_execute: thermodynamically wasteful


# ---------------------------------------------------------------------------
# Energy Budget
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class EnergyBudget:
    """Energy budget for a task.

    All values are in abstract "energy units" (normalized).
    The physical interpretation depends on context:
      - Token count for LLM tasks
      - CPU cycles for computation tasks
      - Byte count for data tasks
    """
    execution_energy: float    # E_execute: cost of producing the result
    verification_energy: float  # E_verify: cost of checking the result
    kolmogorov_proxy: float    # κ: compression ratio of input (complexity)
    vfe: Optional[float] = None  # Variational Free Energy (if computed)

    @property
    def efficiency_ratio(self) -> float:
        """E_execute / E_verify — higher is better.

        > 1.0: task is worth doing (verification is cheaper than execution)
        = 1.0: neutral (verification = execution)
        < 1.0: wasteful (verification costs more than execution)
        """
        if self.verification_energy <= 0:
            return float("inf")  # No verification cost → always proceed
        return self.execution_energy / self.verification_energy

    @property
    def thermodynamic_surplus(self) -> float:
        """E_execute - E_verify: positive means thermodynamically favorable."""
        return self.execution_energy - self.verification_energy


# ---------------------------------------------------------------------------
# Gate Result
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class GateResult:
    """Result of the thermodynamic gate evaluation."""
    verdict: GateVerdict
    budget: EnergyBudget
    reason: str
    warnings: list[str] = field(default_factory=list)

    def to_dict(self) -> dict:
        """Serialize for JSON output."""
        return {
            "verdict": self.verdict.value,
            "execution_energy": self.budget.execution_energy,
            "verification_energy": self.budget.verification_energy,
            "kolmogorov_proxy": self.budget.kolmogorov_proxy,
            "efficiency_ratio": self.budget.efficiency_ratio,
            "thermodynamic_surplus": self.budget.thermodynamic_surplus,
            "vfe": self.budget.vfe,
            "reason": self.reason,
            "warnings": self.warnings,
        }


# ---------------------------------------------------------------------------
# Kolmogorov Complexity Proxy (Python fallback)
# ---------------------------------------------------------------------------

def kolmogorov_proxy(text: str) -> float:
    """Calculate compression ratio as proxy for Kolmogorov complexity.

    κ = |zlib(utf8(s))| / |utf8(s)|

    Interpretation:
      κ < 0.15 : Highly repetitive / model collapse (Goo)
      0.15-0.80: Normal structured content
      κ > 0.80 : High entropy / near-random (potential adversarial)

    Uses Rust implementation when available for ~10x speedup.
    """
    if _RUST_AVAILABLE:
        return _rust_kappa(text)

    # Python fallback
    raw = text.encode("utf-8")
    if not raw:
        return 0.0
    compressed = zlib.compress(raw, level=9)
    return len(compressed) / len(raw)


# ---------------------------------------------------------------------------
# Execution Energy Estimation
# ---------------------------------------------------------------------------

def estimate_execution_energy(
    text: str,
    *,
    tier: int = 1,
    estimated_tokens: Optional[int] = None,
) -> float:
    """Estimate the execution energy of a task.

    Heuristic based on:
    1. Input length (more input → more processing)
    2. Kolmogorov complexity (higher κ → more novel content → more work)
    3. Tier (higher tier → more expensive model)

    Returns energy in normalized units [0, ∞).
    """
    kappa = kolmogorov_proxy(text)
    word_count = len(text.split())

    # Base energy: proportional to input length and novelty
    base = word_count * (0.5 + kappa)

    # Tier multiplier: Tier 1 (local) = 1x, Tier 2 (remote) = 5x, Tier 3 (sovereign) = 25x
    tier_multiplier = {1: 1.0, 2: 5.0, 3: 25.0}.get(tier, float(tier) ** 2)

    # Token estimate adjustment
    if estimated_tokens is not None:
        base = max(base, estimated_tokens * 0.1)

    return base * tier_multiplier


def estimate_verification_energy(
    text: str,
    *,
    has_formal_spec: bool = False,
    has_test_suite: bool = False,
    verification_complexity: str = "standard",
) -> float:
    """Estimate the verification energy of a task.

    Verification is cheaper when:
    - Formal specifications exist (type-check rather than manual review)
    - Test suites exist (automated rather than manual)
    - The task output is structured (easy to parse)

    Verification is more expensive when:
    - Output is free-form text (must read and evaluate)
    - No ground truth exists (must reason from first principles)
    - The task requires domain expertise
    """
    word_count = len(text.split())
    kappa = kolmogorov_proxy(text)

    # Base verification: reading + comprehension
    base = word_count * 0.3

    # Complexity multiplier
    complexity_mult = {
        "trivial": 0.1,    # checksum / type check
        "standard": 0.5,   # code review / output inspection
        "deep": 1.0,       # formal verification / proof check
        "adversarial": 2.0,  # red-team / security audit
    }.get(verification_complexity, 0.5)

    # Formal spec discount
    if has_formal_spec:
        complexity_mult *= 0.3  # Type checkers are cheap

    # Test suite discount
    if has_test_suite:
        complexity_mult *= 0.5  # Automated verification

    # High-entropy inputs are harder to verify (more novel = less checkable)
    entropy_penalty = 1.0 + max(0, kappa - 0.5)

    return base * complexity_mult * entropy_penalty


# ---------------------------------------------------------------------------
# Variational Free Energy (Python fallback)
# ---------------------------------------------------------------------------

def variational_free_energy(
    posterior: list[float],
    prior: list[float],
    likelihood: list[float],
) -> Result[float, str]:
    """Calculate Variational Free Energy: F = Complexity - Accuracy.

    Implements Friston 2010 (Free Energy Principle):
      F = D_KL(Q || P) - E_Q[ln P(o|s)]

    Uses Rust implementation when available.
    """
    if _RUST_AVAILABLE:
        try:
            v = _rust_vfe(posterior, prior, likelihood)
            return Ok(v)
        except Exception as e:
            return Err(f"Rust VFE failed: {e}")

    # Python fallback
    if len(posterior) != len(prior) or len(posterior) != len(likelihood):
        return Err("Distribution dimension mismatch")

    eps = 1e-9

    # Complexity: KL divergence D_KL(Q || P)
    complexity = sum(
        q * (math.log(q + eps) - math.log(p + eps))
        for q, p in zip(posterior, prior)
        if q > eps
    )

    # Accuracy: E_Q[ln P(o|s)]
    accuracy = sum(
        q * math.log(p_o_s + eps) if p_o_s > eps else q * (-10.0)
        for q, p_o_s in zip(posterior, likelihood)
    )

    return Ok(complexity - accuracy)


# ---------------------------------------------------------------------------
# The Thermodynamic Gate
# ---------------------------------------------------------------------------

class ThermodynamicGate:
    """Ω013: Energy-Audited Execution Gate.

    The gate evaluates tasks before execution:

        E_verify < E_execute  →  GO   (worth verifying)
        E_verify ≈ E_execute  →  HOLD (marginal, proceed with caution)
        E_verify > E_execute  →  REJECT (thermodynamically wasteful)

    The gate also checks for:
    - Model collapse (κ < 0.15): input is too repetitive
    - Adversarial probes (κ > 0.90): input is near-random
    - Resource exhaustion: estimated tokens exceed budget
    """

    # Thresholds
    EFFICIENCY_GO: float = 1.5       # E_execute/E_verify > 1.5 → GO
    EFFICIENCY_HOLD: float = 0.8     # 0.8 < ratio < 1.5 → HOLD
    KAPPA_COLLAPSE: float = 0.15     # κ < 0.15 → model collapse
    KAPPA_ADVERSARIAL: float = 0.90  # κ > 0.90 → adversarial

    def evaluate(
        self,
        task_text: str,
        *,
        tier: int = 1,
        estimated_tokens: Optional[int] = None,
        has_formal_spec: bool = False,
        has_test_suite: bool = False,
        verification_complexity: str = "standard",
        max_tokens: Optional[int] = None,
    ) -> GateResult:
        """Evaluate a task through the thermodynamic gate.

        Args:
            task_text: The task description / prompt
            tier: Execution tier (1=local, 2=remote, 3=sovereign)
            estimated_tokens: Expected output tokens (None = unknown)
            has_formal_spec: Whether formal specs exist for verification
            has_test_suite: Whether automated tests exist
            verification_complexity: "trivial" | "standard" | "deep" | "adversarial"
            max_tokens: Maximum token budget (None = unlimited)

        Returns:
            GateResult with verdict and energy budget
        """
        warnings: list[str] = []

        # 1. Compute Kolmogorov proxy
        kappa = kolmogorov_proxy(task_text)

        # 2. Check for degenerate inputs
        if kappa < self.KAPPA_COLLAPSE:
            return GateResult(
                verdict=GateVerdict.REJECT,
                budget=EnergyBudget(
                    execution_energy=0,
                    verification_energy=0,
                    kolmogorov_proxy=kappa,
                ),
                reason=(
                    f"Model collapse detected (κ={kappa:.3f} < {self.KAPPA_COLLAPSE}). "
                    "Input is too repetitive/compressible to be meaningful."
                ),
            )

        if kappa > self.KAPPA_ADVERSARIAL:
            warnings.append(
                f"High entropy input (κ={kappa:.3f} > {self.KAPPA_ADVERSARIAL}). "
                "Possible adversarial probe or garbage input."
            )

        # 3. Estimate energies
        e_execute = estimate_execution_energy(
            task_text, tier=tier, estimated_tokens=estimated_tokens,
        )
        e_verify = estimate_verification_energy(
            task_text,
            has_formal_spec=has_formal_spec,
            has_test_suite=has_test_suite,
            verification_complexity=verification_complexity,
        )

        budget = EnergyBudget(
            execution_energy=e_execute,
            verification_energy=e_verify,
            kolmogorov_proxy=kappa,
        )

        # 4. Check token budget
        if max_tokens is not None and estimated_tokens is not None:
            if estimated_tokens > max_tokens:
                return GateResult(
                    verdict=GateVerdict.REJECT,
                    budget=budget,
                    reason=(
                        f"Token budget exceeded: {estimated_tokens} > {max_tokens}. "
                        "Task requires more resources than allocated."
                    ),
                    warnings=warnings,
                )

        # 5. Apply the fundamental law: E_verify < E_execute
        ratio = budget.efficiency_ratio

        if ratio >= self.EFFICIENCY_GO:
            verdict = GateVerdict.GO
            reason = (
                f"Thermodynamically favorable (ratio={ratio:.2f}). "
                f"Execution energy ({e_execute:.1f}) justifies verification ({e_verify:.1f})."
            )
        elif ratio >= self.EFFICIENCY_HOLD:
            verdict = GateVerdict.HOLD
            reason = (
                f"Marginal efficiency (ratio={ratio:.2f}). "
                f"Execution ({e_execute:.1f}) ≈ verification ({e_verify:.1f}). "
                "Proceed with lightweight checks only."
            )
        else:
            verdict = GateVerdict.REJECT
            reason = (
                f"Thermodynamically wasteful (ratio={ratio:.2f}). "
                f"Verification ({e_verify:.1f}) exceeds execution ({e_execute:.1f}). "
                "Task is trivial or adversarial."
            )

        return GateResult(
            verdict=verdict,
            budget=budget,
            reason=reason,
            warnings=warnings,
        )

    def evaluate_with_vfe(
        self,
        task_text: str,
        posterior: list[float],
        prior: list[float],
        likelihood: list[float],
        **kwargs,
    ) -> GateResult:
        """Evaluate with additional Variational Free Energy check.

        Computes VFE = D_KL(Q||P) - E_Q[ln P(o|s)] and incorporates
        it into the gate decision. High VFE means the agent's beliefs
        are far from reality — additional caution needed.
        """
        result = self.evaluate(task_text, **kwargs)

        vfe_result = variational_free_energy(posterior, prior, likelihood)

        if vfe_result.is_ok:
            vfe_val = vfe_result.unwrap()
            # Update budget with VFE
            budget = EnergyBudget(
                execution_energy=result.budget.execution_energy,
                verification_energy=result.budget.verification_energy,
                kolmogorov_proxy=result.budget.kolmogorov_proxy,
                vfe=vfe_val,
            )
            warnings = list(result.warnings)

            if vfe_val > 5.0:
                warnings.append(
                    f"High VFE ({vfe_val:.2f}): agent beliefs diverge from reality. "
                    "Consider recalibrating."
                )

            return GateResult(
                verdict=result.verdict,
                budget=budget,
                reason=result.reason,
                warnings=warnings,
            )

        return result

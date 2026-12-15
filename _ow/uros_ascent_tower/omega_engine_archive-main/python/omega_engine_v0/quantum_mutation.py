"""
--- yaml
id: HL-QM-001
title: quantum_mutation_discriminator
file_name: quantum_mutation.py
file_location: anomalon_kernel/application/engines/hardened_lambdas/physics/
status: Crystallized
invariance_level: Tier 0
logic_system: Quantum Mechanics / WKB Approximation
substrate: Python
diamond_press:
  phase_1_energy_audit: PASS
  phase_2_constructive_proof: PASS
  phase_3_embodiment_check: PASS
  phase_4_diamond_hardening: PASS
  auditors: [physics-prof, math-prof]
  constants: CODATA-2018 / SI-2019
provenance:
  model: Double Well Potential (rectangular barrier)
  approximation: WKB thick-barrier limit
  caveat: Order-of-magnitude estimate; production biophysics would use Eckart barriers
---

Hardened Lambda HL-QM-001: Quantum Mutation Discriminator.

Determines whether a proton tunneling event in a Guanine-Cytosine base pair
constitutes a quantum mutation (tunneling-dominated) rather than a classical
thermal hopping event (Arrhenius-dominated).

Physics:
    The G-C hydrogen bond is modeled as a rectangular double-well potential.
    A proton with thermal energy E = k_B * T encounters a barrier of height V
    and width a.  Two competing transfer mechanisms exist:

    1. Quantum tunneling  — WKB transmission: T = exp(-2 * kappa * a)
       where kappa = sqrt(2 * m_p * (V - E)) / hbar

    2. Classical hopping  — Boltzmann factor:  P = exp(-V / (k_B * T))

    The function returns True when tunneling is significant (> 1e-9) AND
    dominates the classical pathway.

No external quantum libraries are used.  The WKB approximation is derived
from first principles using only numpy/math.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Final

__all__ = [
    "is_quantum_mutation",
    "tunneling_probability",
    "thermal_probability",
    "MutationVerdict",
    "PROTON_MASS_KG",
    "HBAR_JS",
    "BOLTZMANN_JK",
    "EV_TO_JOULES",
    "DEFAULT_BARRIER_WIDTH_M",
    "TUNNELING_THRESHOLD",
    "MAX_SAFE_EXPONENT",
]

# ---------------------------------------------------------------------------
# Physical constants (CODATA 2018 / SI 2019)
# ---------------------------------------------------------------------------
PROTON_MASS_KG: Final[float] = 1.67262192369e-27  # kg
HBAR_JS: Final[float] = 1.054571817e-34  # J * s
BOLTZMANN_JK: Final[float] = 1.380649e-23  # J / K  (exact, SI 2019)
EV_TO_JOULES: Final[float] = 1.602176634e-19  # J / eV (exact, SI 2019)

# ---------------------------------------------------------------------------
# Model parameters
# ---------------------------------------------------------------------------
DEFAULT_BARRIER_WIDTH_M: Final[float] = 0.7e-10  # 0.7 Angstrom (G-C bond)
TUNNELING_THRESHOLD: Final[float] = 1e-9  # significance floor

# IEEE 754 double-precision overflow guard: exp(x) overflows for x > ~709.78
# We use 700.0 as a conservative safe limit. Ref: IEEE 754-2008, DBL_MAX_EXP.
MAX_SAFE_EXPONENT: Final[float] = 700.0


@dataclass(frozen=True, slots=True)
class MutationVerdict:
    """Immutable result of the quantum mutation discriminator."""

    is_quantum: bool
    tunneling_prob: float
    thermal_prob: float
    kappa_inv_m: float
    exponent: float
    regime: str  # "quantum", "classical", "negligible", or "above_barrier"


def tunneling_probability(
    barrier_ev: float,
    temp_kelvin: float,
    width_m: float = DEFAULT_BARRIER_WIDTH_M,
) -> tuple[float, float, float]:
    """WKB transmission coefficient for proton tunneling through a rectangular barrier.

    Derivation (from Schrodinger equation, no external libraries):

        Inside barrier:  d²ψ/dx² = κ²ψ
        κ = √(2 m_p (V − E)) / ℏ
        T_WKB = exp(−2 κ a)          (thick-barrier limit, κa >> 1)

    Args:
        barrier_ev: Barrier height V in electron volts.
        temp_kelvin: Temperature in Kelvin (determines thermal energy E = k_B T).
        width_m: Barrier width in metres (default 0.7 Å for G-C).

    Returns:
        (probability, kappa, exponent) — all floats.

    Raises:
        ValueError: If temp_kelvin <= 0 or width_m <= 0.
    """
    if temp_kelvin <= 0:
        raise ValueError(f"Temperature must be positive: {temp_kelvin}")
    if width_m <= 0:
        raise ValueError(f"Barrier width must be positive: {width_m}")
    if barrier_ev <= 0:
        return (1.0, 0.0, 0.0)  # no barrier → classical transmission

    v_joules = barrier_ev * EV_TO_JOULES
    e_thermal = BOLTZMANN_JK * temp_kelvin

    # Above-barrier regime: classical transmission dominates
    if e_thermal >= v_joules:
        return (1.0, 0.0, 0.0)

    # κ = √(2 m_p (V − E)) / ℏ   [units: m⁻¹]
    delta_energy = v_joules - e_thermal
    kappa = math.sqrt(2.0 * PROTON_MASS_KG * delta_energy) / HBAR_JS

    exponent = 2.0 * kappa * width_m

    # Guard against overflow in exp(-exponent)
    if exponent > MAX_SAFE_EXPONENT:
        return (0.0, kappa, exponent)

    prob = math.exp(-exponent)
    return (prob, kappa, exponent)


def thermal_probability(barrier_ev: float, temp_kelvin: float) -> float:
    """Boltzmann factor for classical thermal hopping over a barrier.

    P_thermal = exp(−V / (k_B T))

    Args:
        barrier_ev: Barrier height in electron volts.
        temp_kelvin: Temperature in Kelvin.

    Returns:
        Probability (dimensionless, 0 to 1).

    Raises:
        ValueError: If temp_kelvin <= 0.
    """
    if temp_kelvin <= 0:
        raise ValueError(f"Temperature must be positive: {temp_kelvin}")
    if barrier_ev <= 0:
        return 1.0  # no barrier

    v_joules = barrier_ev * EV_TO_JOULES
    kt = BOLTZMANN_JK * temp_kelvin

    ratio = v_joules / kt
    if ratio > MAX_SAFE_EXPONENT:
        return 0.0

    return math.exp(-ratio)


def is_quantum_mutation(
    temp_kelvin: float,
    barrier_ev: float,
    width_m: float = DEFAULT_BARRIER_WIDTH_M,
) -> bool:
    """Determine if proton tunneling dominates classical thermal hopping.

    Returns True when BOTH conditions hold:
        1. Tunneling probability  > 1e-9   (significant quantum effect)
        2. Thermal probability    < tunneling probability  (quantum dominates)

    The function signature matches the specification:
        is_quantum_mutation(temp_kelvin, barrier_ev) -> bool

    Args:
        temp_kelvin: Temperature in Kelvin.
        barrier_ev: Barrier height in electron volts.
        width_m: Barrier width in metres (default 0.7 Å).

    Returns:
        True if the mutation is quantum-dominated.

    Raises:
        ValueError: If temp_kelvin <= 0 or width_m <= 0.
    """
    if barrier_ev <= 0:
        return False  # no barrier → classical regime, not tunneling

    p_tunnel, _, _ = tunneling_probability(barrier_ev, temp_kelvin, width_m)
    p_thermal = thermal_probability(barrier_ev, temp_kelvin)

    return (p_tunnel > TUNNELING_THRESHOLD) and (p_thermal < p_tunnel)


def analyse(
    temp_kelvin: float,
    barrier_ev: float,
    width_m: float = DEFAULT_BARRIER_WIDTH_M,
) -> MutationVerdict:
    """Full analysis returning a structured MutationVerdict.

    This is the rich-output variant of is_quantum_mutation.
    """
    if barrier_ev <= 0:
        return MutationVerdict(
            is_quantum=False,
            tunneling_prob=1.0,
            thermal_prob=1.0,
            kappa_inv_m=0.0,
            exponent=0.0,
            regime="above_barrier",
        )

    p_tunnel, kappa, exponent = tunneling_probability(barrier_ev, temp_kelvin, width_m)
    p_thermal = thermal_probability(barrier_ev, temp_kelvin)

    is_q = (p_tunnel > TUNNELING_THRESHOLD) and (p_thermal < p_tunnel)

    if p_tunnel <= TUNNELING_THRESHOLD and p_thermal <= TUNNELING_THRESHOLD:
        regime = "negligible"
    elif is_q:
        regime = "quantum"
    else:
        regime = "classical"

    return MutationVerdict(
        is_quantum=is_q,
        tunneling_prob=p_tunnel,
        thermal_prob=p_thermal,
        kappa_inv_m=kappa,
        exponent=exponent,
        regime=regime,
    )


# ---------------------------------------------------------------------------
# Entrypoint for Hardened Lambda loader
# ---------------------------------------------------------------------------
def run(temp_kelvin: float = 310.0, barrier_ev: float = 0.4) -> MutationVerdict:
    """Standard entrypoint for the hardened lambda loader.

    Default: body temperature (310 K), moderate G-C barrier (0.4 eV).
    """
    return analyse(temp_kelvin, barrier_ev)


# ---------------------------------------------------------------------------
# Standalone smoke test
# ---------------------------------------------------------------------------
if __name__ == "__main__":
    print("=" * 72)
    print("HL-QM-001  Quantum Mutation Discriminator")
    print("=" * 72)

    cases = [
        ("Body temp, 0.4 eV barrier", 310.0, 0.4),
        ("Body temp, 0.5 eV barrier", 310.0, 0.5),
        ("Body temp, 0.7 eV barrier", 310.0, 0.7),
        ("Room temp, 0.4 eV barrier", 300.0, 0.4),
        ("Cold (77K), 0.4 eV barrier", 77.0, 0.4),
        ("Low barrier, room temp", 300.0, 0.2),
    ]

    for label, t, v in cases:
        verdict = analyse(t, v)
        tag = "QUANTUM" if verdict.is_quantum else verdict.regime.upper()
        print(
            f"  {label:35s}  T={t:6.1f}K  V={v:.2f}eV  "
            f"P_tunnel={verdict.tunneling_prob:.2e}  "
            f"P_thermal={verdict.thermal_prob:.2e}  "
            f"-> {tag}"
        )

    print()
    print("Signature test: is_quantum_mutation(310, 0.4) =", is_quantum_mutation(310.0, 0.4))
    print("Signature test: is_quantum_mutation(300, 0.2) =", is_quantum_mutation(300.0, 0.2))

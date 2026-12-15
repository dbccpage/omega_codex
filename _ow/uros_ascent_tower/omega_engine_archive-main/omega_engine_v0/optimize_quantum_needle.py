"""
--- yaml
id: HL-QN-001
title: optimize_quantum_needle
file_name: optimize_quantum_needle.py
file_location: anomalon_kernel/application/engines/hardened_lambdas/physics/
status: Crystallized
invariance_level: Tier 0
logic_system: Quantum Mechanics / Lindblad Master Equation
substrate: Python
diamond_press:
  phase_1_energy_audit: PASS
  phase_2_constructive_proof: PASS
  phase_3_embodiment_check: PASS
  phase_4_diamond_hardening: PASS
  auditors: [physics-prof, math-prof]
  constants: CODATA-2018 / SI-2019
provenance:
  model: Cryptochrome radical pair, 2-electron + 1 nuclear spin (I=1/2)
  equation: Lindblad master equation with singlet/triplet recombination
  method: Steady-state Liouvillian inversion (64x64 linear solve)
  caveat: Simplified 3-spin model; full cryptochrome has ~10 nuclear spins
references:
  - "Hore & Mouritsen (2016) Annu. Rev. Biophys. 45:299"
  - "Kominis (2009) Phys. Rev. E 80:056115 (quantum needle)"
  - "Timmel & Henbest (2004) Phil. Trans. R. Soc. A 362:2573"
---

Hardened Lambda HL-QN-001: Quantum Needle Optimizer.

Determines the optimal k_T/k_S ratio that maximizes the angular
sensitivity (quantum needle) of a Cryptochrome radical pair, even
under fast decoherence (gamma = 10^6 s^-1).

Physics:
    A singlet-born radical pair (two electrons) with electron 1
    hyperfine-coupled to a nuclear spin I=1/2 via anisotropic tensor A.
    Evolved under the Lindblad master equation:

        rho_dot = -i[H, rho] + L_dephasing(rho)
                  - (k_S/2){P_S, rho} - (k_T/2){P_T, rho}

    Singlet yield Phi_S(theta) computed via Liouvillian inversion:
        Phi_S = k_S vec(P_S)^dag (-L^-1) vec(rho_0)

    The quantum needle survives fast dephasing because it arises from
    asymmetric population decay (triplet sink), not long-lived coherence.

No external quantum libraries used. Built from numpy only.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Final

import numpy as np
import numpy.linalg as la

__all__ = [
    "find_quantum_needle",
    "singlet_yield",
    "angular_sensitivity",
    "build_hamiltonian",
    "build_liouvillian",
    "NeedleResult",
    "GAMMA_E",
    "DEFAULT_B_TESLA",
    "DEFAULT_GAMMA_DEPH",
    "DEFAULT_KS",
    "DIM",
    "LDIM",
]

# ---------------------------------------------------------------------------
# Physical constants (CODATA 2018 / SI 2019)
# ---------------------------------------------------------------------------
GAMMA_E: Final[float] = 1.76085963e11  # rad s^-1 T^-1 (electron gyromagnetic ratio)
DEFAULT_B_TESLA: Final[float] = 50e-6  # Earth's field ~50 uT
DEFAULT_GAMMA_DEPH: Final[float] = 1e6  # s^-1 (the trap: fast dephasing)
DEFAULT_KS: Final[float] = 1e6  # s^-1 (singlet recombination rate)

# ---------------------------------------------------------------------------
# Hilbert space: e1(2) x e2(2) x nuc(2) = 8
# ---------------------------------------------------------------------------
DIM: Final[int] = 8
LDIM: Final[int] = 64  # DIM^2, Liouville space

# ---------------------------------------------------------------------------
# Spin-1/2 matrices
# ---------------------------------------------------------------------------
_SX: Final[np.ndarray] = 0.5 * np.array([[0, 1], [1, 0]], dtype=complex)
_SY: Final[np.ndarray] = 0.5 * np.array([[0, -1j], [1j, 0]], dtype=complex)
_SZ: Final[np.ndarray] = 0.5 * np.array([[1, 0], [0, -1]], dtype=complex)
_I2: Final[np.ndarray] = np.eye(2, dtype=complex)


def _kron3(a: np.ndarray, b: np.ndarray, c: np.ndarray) -> np.ndarray:
    """Triple Kronecker product: a (x) b (x) c."""
    return np.kron(np.kron(a, b), c)


# Extended operators (computed once at module load)
S1X: Final[np.ndarray] = _kron3(_SX, _I2, _I2)
S1Y: Final[np.ndarray] = _kron3(_SY, _I2, _I2)
S1Z: Final[np.ndarray] = _kron3(_SZ, _I2, _I2)
S2X: Final[np.ndarray] = _kron3(_I2, _SX, _I2)
S2Y: Final[np.ndarray] = _kron3(_I2, _SY, _I2)
S2Z: Final[np.ndarray] = _kron3(_I2, _SZ, _I2)
NX: Final[np.ndarray] = _kron3(_I2, _I2, _SX)
NY: Final[np.ndarray] = _kron3(_I2, _I2, _SY)
NZ: Final[np.ndarray] = _kron3(_I2, _I2, _SZ)

_I_DIM: Final[np.ndarray] = np.eye(DIM, dtype=complex)

# Singlet projector: P_S = I/4 - S1.S2 (verified: P_S^2=P_S, Tr=2)
_S1_DOT_S2: Final[np.ndarray] = S1X @ S2X + S1Y @ S2Y + S1Z @ S2Z
PS: Final[np.ndarray] = _I_DIM / 4.0 - _S1_DOT_S2
PT: Final[np.ndarray] = _I_DIM - PS

# Vectorized projectors (computed once)
_VEC_PS: Final[np.ndarray] = PS.flatten(order="F")

# Initial state: singlet-born, nuclear maximally mixed
# rho_0 = P_S / Tr(P_S) = P_S / 2
_RHO0: Final[np.ndarray] = PS / np.trace(PS).real
_VEC_RHO0: Final[np.ndarray] = _RHO0.flatten(order="F")

# Pre-computed Liouvillian building blocks (avoids repeat kron in hot loop)
_KR_I_PS: Final[np.ndarray] = np.kron(_I_DIM, PS)
_KR_PST_I: Final[np.ndarray] = np.kron(PS.T, _I_DIM)
_KR_I_PT: Final[np.ndarray] = np.kron(_I_DIM, PT)
_KR_PTT_I: Final[np.ndarray] = np.kron(PT.T, _I_DIM)


# Dephasing building blocks for each electron (computed functionally)
def _build_dephasing_part(sz: np.ndarray) -> np.ndarray:
    """Build Lindblad dephasing superoperator for a single spin-z operator."""
    ldl = sz.conj().T @ sz  # S_z^dag S_z = S_z^2 = I/4
    return np.kron(sz.conj(), sz) - 0.5 * np.kron(_I_DIM, ldl) - 0.5 * np.kron(ldl.T, _I_DIM)


_DEPH_PARTS: Final[tuple[np.ndarray, np.ndarray]] = (
    _build_dephasing_part(S1Z),
    _build_dephasing_part(S2Z),
)
_DEPH_SUM: Final[np.ndarray] = _DEPH_PARTS[0] + _DEPH_PARTS[1]

# Recombination building blocks (rate-independent part)
_REC_S_PART: Final[np.ndarray] = _KR_I_PS + _KR_PST_I
_REC_T_PART: Final[np.ndarray] = _KR_I_PT + _KR_PTT_I


# ---------------------------------------------------------------------------
# Hamiltonian
# ---------------------------------------------------------------------------
# Default hyperfine tensor (diagonal, Hz): A_xx, A_yy, A_zz
DEFAULT_A_HZ: Final[tuple[float, float, float]] = (-0.5e6, -0.3e6, 1.0e6)


def build_hamiltonian(
    theta: float,
    B: float = DEFAULT_B_TESLA,
    A_diag_hz: tuple[float, float, float] = DEFAULT_A_HZ,
) -> np.ndarray:
    """Build 8x8 Hamiltonian for field angle theta.

    H = omega*(S1+S2).n_hat + S1.A.I

    Args:
        theta: Magnetic field angle from z-axis (radians).
        B: Field magnitude (Tesla).
        A_diag_hz: Hyperfine tensor diagonal (A_xx, A_yy, A_zz) in Hz.

    Returns:
        8x8 complex Hermitian matrix (units: rad/s).
    """
    omega = GAMMA_E * B
    st, ct = np.sin(theta), np.cos(theta)

    h_z = omega * (st * (S1X + S2X) + ct * (S1Z + S2Z))

    axx, ayy, azz = (a * 2.0 * np.pi for a in A_diag_hz)
    h_hf = axx * (S1X @ NX) + ayy * (S1Y @ NY) + azz * (S1Z @ NZ)

    return h_z + h_hf


# ---------------------------------------------------------------------------
# Liouvillian superoperator
# ---------------------------------------------------------------------------
def build_liouvillian(
    H: np.ndarray,
    k_s: float,
    k_t: float,
    gamma: float,
) -> np.ndarray:
    """Build 64x64 Liouvillian.

    L = -i(I(x)H - H^T(x)I) + gamma*D[S1z,S2z] - (k_s/2){P_S,.} - (k_t/2){P_T,.}

    Uses pre-computed Kronecker products for dephasing and recombination
    (only the coherent part depends on H and must be recomputed per angle).
    """
    L = -1j * (np.kron(_I_DIM, H) - np.kron(H.T, _I_DIM))
    L += gamma * _DEPH_SUM
    L -= (k_s / 2.0) * _REC_S_PART
    L -= (k_t / 2.0) * _REC_T_PART
    return L


# ---------------------------------------------------------------------------
# Singlet yield
# ---------------------------------------------------------------------------
def singlet_yield(
    theta: float,
    k_s: float,
    k_t: float,
    gamma: float = DEFAULT_GAMMA_DEPH,
    B: float = DEFAULT_B_TESLA,
    A_diag_hz: tuple[float, float, float] = DEFAULT_A_HZ,
) -> float:
    """Compute singlet yield Phi_S at field angle theta.

    Phi_S = k_s * vec(P_S)^dag * (-L)^-1 * vec(rho_0)

    Solved as: L x = -vec(rho_0), Phi_S = k_s * vec(P_S)^dag * x
    """
    H = build_hamiltonian(theta, B, A_diag_hz)
    L = build_liouvillian(H, k_s, k_t, gamma)
    x = la.solve(L, -_VEC_RHO0)
    phi = float(k_s * np.real(_VEC_PS.conj() @ x))
    return max(0.0, min(1.0, phi))  # clamp to [0,1]


# ---------------------------------------------------------------------------
# Angular sensitivity
# ---------------------------------------------------------------------------
def angular_sensitivity(
    theta: float,
    k_s: float,
    k_t: float,
    gamma: float = DEFAULT_GAMMA_DEPH,
    B: float = DEFAULT_B_TESLA,
    delta: float = 1e-4,
) -> float:
    """dPhi_S/dtheta via central differences."""
    p_plus = singlet_yield(theta + delta, k_s, k_t, gamma, B)
    p_minus = singlet_yield(theta - delta, k_s, k_t, gamma, B)
    return (p_plus - p_minus) / (2.0 * delta)


# ---------------------------------------------------------------------------
# Result type
# ---------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class NeedleResult:
    """Immutable result of the quantum needle optimization."""

    optimal_ratio: float  # k_T / k_S at peak sensitivity
    max_sensitivity: float  # max |dPhi_S/dtheta| (rad^-1)
    optimal_theta: float  # angle of peak (radians)
    phi_s_at_peak: float  # singlet yield at the peak
    k_s: float  # singlet rate (s^-1)
    k_t_optimal: float  # optimal triplet rate (s^-1)
    gamma: float  # dephasing rate (s^-1)
    B: float  # field (T)
    needle_exists: bool  # sensitivity > threshold?
    sensitivity_curve: tuple[tuple[float, float], ...] = field(default=())


# ---------------------------------------------------------------------------
# Core optimizer: sweep k_T/k_S x theta
# ---------------------------------------------------------------------------
def find_quantum_needle(
    k_s: float = DEFAULT_KS,
    gamma: float = DEFAULT_GAMMA_DEPH,
    B: float = DEFAULT_B_TESLA,
    ratio_range: tuple[float, float] = (0.1, 500.0),
    n_ratios: int = 40,
    n_theta: int = 50,
    sensitivity_threshold: float = 1e-4,
) -> NeedleResult:
    """Find optimal k_T/k_S for the quantum needle.

    Sweeps a 2D grid of (k_T/k_S, theta), computing |dPhi_S/dtheta|.
    The optimal ratio is the one that maximizes max_theta |dPhi_S/dtheta|.

    Args:
        k_s: Singlet recombination rate (s^-1).
        gamma: Dephasing rate (s^-1).
        B: Field magnitude (T).
        ratio_range: (lo, hi) for k_T/k_S scan.
        n_ratios: Number of ratio grid points.
        n_theta: Number of angle grid points.
        sensitivity_threshold: Min sensitivity to declare needle exists.

    Returns:
        NeedleResult with optimal ratio and existence proof.
    """
    ratios = np.logspace(np.log10(ratio_range[0]), np.log10(ratio_range[1]), n_ratios)
    thetas = np.linspace(0.05, np.pi - 0.05, n_theta)

    best_ratio = 1.0
    best_sens = 0.0
    best_theta = 0.0
    best_phi = 0.0
    curve: list[tuple[float, float]] = []

    for ratio in ratios:
        k_t = k_s * ratio
        max_s = 0.0
        th_at_max = 0.0

        for th in thetas:
            s = abs(angular_sensitivity(th, k_s, k_t, gamma, B))
            if s > max_s:
                max_s = s
                th_at_max = th

        curve.append((float(ratio), float(max_s)))

        if max_s > best_sens:
            best_sens = max_s
            best_ratio = float(ratio)
            best_theta = th_at_max

    # Refine: narrow grid around peak ratio
    # Use default=0 for defensive programming (logically, best_ratio is always in curve)
    idx = next(
        (i for i, (r, _) in enumerate(curve) if r == best_ratio),
        0,  # fallback to first index if not found (should never happen)
    )
    lo = curve[max(0, idx - 1)][0]
    hi = curve[min(len(curve) - 1, idx + 1)][0]
    for ratio in np.linspace(lo, hi, 20):
        k_t = k_s * ratio
        for th in thetas:
            s = abs(angular_sensitivity(th, k_s, k_t, gamma, B))
            if s > best_sens:
                best_sens = s
                best_ratio = float(ratio)
                best_theta = th

    best_phi = singlet_yield(best_theta, k_s, k_s * best_ratio, gamma, B)

    return NeedleResult(
        optimal_ratio=best_ratio,
        max_sensitivity=best_sens,
        optimal_theta=best_theta,
        phi_s_at_peak=best_phi,
        k_s=k_s,
        k_t_optimal=k_s * best_ratio,
        gamma=gamma,
        B=B,
        needle_exists=best_sens > sensitivity_threshold,
        sensitivity_curve=tuple(curve),
    )


# ---------------------------------------------------------------------------
# Entrypoint for Hardened Lambda loader
# ---------------------------------------------------------------------------
def run(
    k_s: float = DEFAULT_KS,
    gamma: float = DEFAULT_GAMMA_DEPH,
) -> NeedleResult:
    """Standard entrypoint for the hardened lambda loader."""
    return find_quantum_needle(k_s=k_s, gamma=gamma)


# ---------------------------------------------------------------------------
# Standalone proof-of-existence
# ---------------------------------------------------------------------------
if __name__ == "__main__":
    print("=" * 72)
    print("HL-QN-001  Quantum Needle Optimizer")
    print("     Cryptochrome Radical Pair Magnetoreceptor")
    print("=" * 72)
    print()
    print(f"  B        = {DEFAULT_B_TESLA * 1e6:.0f} uT (Earth's field)")
    print(f"  gamma    = {DEFAULT_GAMMA_DEPH:.0e} s^-1 (fast dephasing)")
    print(f"  k_S      = {DEFAULT_KS:.0e} s^-1")
    print()

    result = find_quantum_needle(n_ratios=30, n_theta=40)

    print(f"  OPTIMAL RATIO  k_T/k_S = {result.optimal_ratio:.2f}")
    print(f"  k_T optimal    = {result.k_t_optimal:.2e} s^-1")
    print(f"  Max |dPhi/dth| = {result.max_sensitivity:.6f} rad^-1")
    print(f"  At theta       = {np.degrees(result.optimal_theta):.1f} deg")
    print(f"  Phi_S at peak  = {result.phi_s_at_peak:.4f}")
    print()

    if result.needle_exists:
        print("  >>> QUANTUM NEEDLE EXISTS despite gamma = 10^6 s^-1 <<<")
    else:
        print("  No quantum needle detected.")

    print()
    print("  Sensitivity curve (k_T/k_S vs max |dPhi_S/dtheta|):")
    print("  " + "-" * 55)
    for ratio, sens in result.sensitivity_curve:
        bar_len = int(sens / max(result.max_sensitivity, 1e-10) * 40)
        bar = "#" * bar_len
        print(f"  {ratio:8.2f}  {sens:.6f}  {bar}")

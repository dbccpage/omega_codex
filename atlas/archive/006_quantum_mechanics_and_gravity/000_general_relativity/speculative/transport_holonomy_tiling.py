"""Transport amplitude a = 3/pi, directional SU(2)/U(3) holonomy, and {3,6} Regge tiling.

Decomposed and repaired from master_l1_derivation.py (execute_28, 31, 32, 33, 34):
- Evaluates forward covariance ||W'_fwd - V_1 W_fwd V_1^dag||_F directly and compares the
  transformed reversed word against its own reversed-word baseline (eliminating the false positive
  when gauge frames are trivial I_3 on non-commuting links).
- Separates unitarity attenuation Tr(I - U^dag U)/3 (which vanishes for every unitary U, including
  diag(-1, -1, 1)) from conjugacy-sensitive Wilson loop trace observables Re Tr(I - U)/3.
- Uses cancellation-safe Taylor expansion for 1 - sinc(h)^2 at small half-sector angles h,
  preserving finite deficits (~8.225e-19) and Shannon capacities (~30.038 bits) at N = 10^9.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from .core import (
    DomainError,
    Err,
    GateStatus,
    LandauReceipt,
    Ok,
    Result,
    guard_int,
    guard_nonnegative_float,
    guard_positive_float,
)

TRANSPORT_AMPLITUDE_N3: float = 3.0 / math.pi
EDGE_DEFICIT_N3: float = 1.0 - (TRANSPORT_AMPLITUDE_N3**2)
LOOP_DEFICIT_N3: float = 1.0 - (TRANSPORT_AMPLITUDE_N3**6)


def _one_minus_sinc_sq(h: float) -> float:
    """Compute 1 - (sin(h)/h)^2 without catastrophic cancellation for small |h|."""
    ah = abs(h)
    if ah < 1e-4:
        h2 = h * h
        return (h2 / 3.0) * (1.0 - (2.0 * h2) / 15.0 + (h2 * h2) / 105.0)
    a = math.sin(h) / h
    return 1.0 - (a * a)


def _sinc(h: float) -> float:
    if abs(h) < 1e-8:
        h2 = h * h
        return 1.0 - h2 / 6.0 + (h2 * h2) / 120.0
    return math.sin(h) / h


@dataclass(frozen=True, slots=True)
class TransportAmplitudeReceipt:
    """Receipt for N=3 transport amplitude a = sinc(pi/6) = 3/pi and N-gon monotonicity."""

    n_vertices: int
    voronoi_half_sector_rad: float
    interior_half_angle_rad: float
    angles_agree_at_n: bool
    amplitude_voronoi: float
    amplitude_interior: float
    single_edge_deficit: float
    three_edge_loop_deficit: float
    shannon_capacity_bits_per_edge: float
    voronoi_deficit_maximized_at_n3: bool
    interior_amplitude_maximized_at_n3: bool
    sector_choice_uniquely_forced: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, TransportAmplitudeReceipt):
            return False
        return (
            self.n_vertices,
            self.voronoi_half_sector_rad,
            self.interior_half_angle_rad,
            self.angles_agree_at_n,
            self.amplitude_voronoi,
            self.amplitude_interior,
            self.single_edge_deficit,
            self.three_edge_loop_deficit,
            self.shannon_capacity_bits_per_edge,
            self.voronoi_deficit_maximized_at_n3,
            self.interior_amplitude_maximized_at_n3,
            self.sector_choice_uniquely_forced,
            self.authority_effect,
        ) == (
            other.n_vertices,
            other.voronoi_half_sector_rad,
            other.interior_half_angle_rad,
            other.angles_agree_at_n,
            other.amplitude_voronoi,
            other.amplitude_interior,
            other.single_edge_deficit,
            other.three_edge_loop_deficit,
            other.shannon_capacity_bits_per_edge,
            other.voronoi_deficit_maximized_at_n3,
            other.interior_amplitude_maximized_at_n3,
            other.sector_choice_uniquely_forced,
            other.authority_effect,
        )


def evaluate_transport_amplitude(
    n_vertices: int = 3,
) -> Result[TransportAmplitudeReceipt, DomainError]:
    """Evaluate Voronoi vs interior-angle sinc transport amplitudes and deficits safely."""
    chk = guard_int(n_vertices, "n_vertices", min_val=3)
    if isinstance(chk, Err):
        return chk
    nv = chk.value

    h_vor = math.pi / (2.0 * nv)
    h_int = math.pi * (nv - 2) / (2.0 * nv)
    a_vor = _sinc(h_vor)
    a_int = _sinc(h_int)
    d1 = _one_minus_sinc_sq(h_vor)
    d3 = d1 * (3.0 - 3.0 * d1 + d1 * d1)
    if d1 <= 0.0 or not math.isfinite(d1):
        return Err(
            DomainError("UNDERFLOW_DEFICIT", f"Deficit underflowed at n_vertices={nv}"),
            refusal=True,
        )
    # Since 1 + a^2 / (1 - a^2) == 1 / d1 identically, -0.5 * log2(d1) avoids cancellation
    shannon_c = -0.5 * math.log2(d1)

    vor_deficits = [_one_minus_sinc_sq(math.pi / (2 * k)) for k in range(3, 25)]
    int_amps = [_sinc(math.pi * (k - 2) / (2 * k)) for k in range(3, 25)]

    vor_max_n3 = all(vor_deficits[i] > vor_deficits[i + 1] for i in range(len(vor_deficits) - 1))
    int_max_n3 = all(int_amps[i] > int_amps[i + 1] for i in range(len(int_amps) - 1))

    return Ok(
        TransportAmplitudeReceipt(
            n_vertices=nv,
            voronoi_half_sector_rad=h_vor,
            interior_half_angle_rad=h_int,
            angles_agree_at_n=abs(h_vor - h_int) < 1e-14,
            amplitude_voronoi=a_vor,
            amplitude_interior=a_int,
            single_edge_deficit=d1,
            three_edge_loop_deficit=d3,
            shannon_capacity_bits_per_edge=shannon_c,
            voronoi_deficit_maximized_at_n3=vor_max_n3,
            interior_amplitude_maximized_at_n3=int_max_n3,
        )
    )


def random_haar_unitary(dim: int, rng: np.random.Generator) -> np.ndarray:
    """Sample a true Haar-distributed U(dim) matrix (dim^2 real DOF) via complex Ginibre QR."""
    z = (rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))) / math.sqrt(2.0)
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = diag / np.where(np.abs(diag) > 1e-15, np.abs(diag), 1.0)
    return np.asarray(q * ph, dtype=complex)


@dataclass(frozen=True, slots=True)
class HolonomyGaugeReceipt:
    """Receipt for SU(2) holonomy, U(3) matrix covariance, and same-word reversed controls."""

    alpha_unit: float
    su2_loop_trace: float
    su2_effective_angle_rad: float
    u3_scalar_edge_deficit: float
    u3_scalar_loop_deficit: float
    forward_covariance_frobenius_err: float
    u3_nonscalar_forward_diff: float
    u3_nonscalar_reversed_same_word_diff: float
    u3_nonscalar_reversed_wilson_trace_diff: float
    forward_order_gauge_invariant: bool
    reversed_order_breaks_same_word_gauge: bool
    unitary_attenuation_vanishes_on_half_turn: bool
    wilson_trace_distinguishes_half_turn: bool
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, HolonomyGaugeReceipt):
            return False
        return (
            self.alpha_unit,
            self.su2_loop_trace,
            self.su2_effective_angle_rad,
            self.u3_scalar_edge_deficit,
            self.u3_scalar_loop_deficit,
            self.forward_covariance_frobenius_err,
            self.u3_nonscalar_forward_diff,
            self.u3_nonscalar_reversed_same_word_diff,
            self.u3_nonscalar_reversed_wilson_trace_diff,
            self.forward_order_gauge_invariant,
            self.reversed_order_breaks_same_word_gauge,
            self.unitary_attenuation_vanishes_on_half_turn,
            self.wilson_trace_distinguishes_half_turn,
            self.authority_effect,
        ) == (
            other.alpha_unit,
            other.su2_loop_trace,
            other.su2_effective_angle_rad,
            other.u3_scalar_edge_deficit,
            other.u3_scalar_loop_deficit,
            other.forward_covariance_frobenius_err,
            other.u3_nonscalar_forward_diff,
            other.u3_nonscalar_reversed_same_word_diff,
            other.u3_nonscalar_reversed_wilson_trace_diff,
            other.forward_order_gauge_invariant,
            other.reversed_order_breaks_same_word_gauge,
            other.unitary_attenuation_vanishes_on_half_turn,
            other.wilson_trace_distinguishes_half_turn,
            other.authority_effect,
        )


def _validate_matrix_triple(
    triple: tuple[np.ndarray, np.ndarray, np.ndarray], name: str
) -> Result[tuple[np.ndarray, np.ndarray, np.ndarray], DomainError]:
    if len(triple) != 3:
        return Err(DomainError("INVALID_TRIPLE", f"{name} must contain 3 matrices"), refusal=True)
    out: list[np.ndarray] = []
    for idx, m in enumerate(triple):
        arr = np.asarray(m, dtype=complex)
        if arr.shape != (3, 3) or not bool(np.all(np.isfinite(arr))):
            return Err(
                DomainError(
                    "INVALID_MATRIX_3X3", f"{name}[{idx}] must be a finite 3x3 complex matrix"
                ),
                refusal=True,
            )
        out.append(arr)
    return Ok((out[0], out[1], out[2]))


def _attenuation_observable(mat: np.ndarray) -> float:
    i3 = np.eye(3, dtype=complex)
    return float(np.trace(i3 - mat.conj().T @ mat).real / 3.0)


def _wilson_curvature_observable(mat: np.ndarray) -> float:
    i3 = np.eye(3, dtype=complex)
    return float(np.trace(i3 - mat).real / 3.0)


def verify_holonomy_and_gauge_invariance(
    alpha_unit: float = TRANSPORT_AMPLITUDE_N3,
    seed: int = 42,
    tol: float = 1e-12,
    *,
    links: tuple[np.ndarray, np.ndarray, np.ndarray] | None = None,
    gauge_frames: tuple[np.ndarray, np.ndarray, np.ndarray] | None = None,
) -> Result[HolonomyGaugeReceipt, DomainError]:
    """Verify SU(2) holonomy, U(3) matrix covariance, and same-word reversed gauge controls."""
    a_res = guard_positive_float(alpha_unit, "alpha_unit")
    if isinstance(a_res, Err):
        return a_res
    s_res = guard_int(seed, "seed")
    if isinstance(s_res, Err):
        return s_res
    t_res = guard_nonnegative_float(tol, "tol")
    if isinstance(t_res, Err):
        return t_res
    a_val, ftol = a_res.value, t_res.value

    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    sy = np.array([[0.0, -1j], [1j, 0.0]], dtype=complex)
    i2 = np.eye(2, dtype=complex)

    def su2_step(theta: float) -> np.ndarray:
        m = math.cos(theta) * sx + math.sin(theta) * sy
        return math.cos(a_val) * i2 + 1j * math.sin(a_val) * m

    t_loop_su2 = su2_step(2.0 * math.pi / 3.0) @ su2_step(math.pi / 3.0) @ su2_step(0.0)
    tr_su2 = float(np.trace(t_loop_su2).real)
    eff_angle = math.acos(max(-1.0, min(1.0, 0.5 * tr_su2)))

    rng = np.random.default_rng(s_res.value)
    if gauge_frames is None:
        v1 = random_haar_unitary(3, rng)
        v2 = random_haar_unitary(3, rng)
        v3 = random_haar_unitary(3, rng)
    else:
        gf_res = _validate_matrix_triple(gauge_frames, "gauge_frames")
        if isinstance(gf_res, Err):
            return gf_res
        v1, v2, v3 = gf_res.value

    if links is None:
        t12 = np.diag([a_val, 0.85 * a_val, 0.70 * a_val]).astype(complex)
        t23 = random_haar_unitary(3, rng) @ np.diag([0.95 * a_val, a_val, 0.80 * a_val])
        t31 = random_haar_unitary(3, rng) @ np.diag([0.75 * a_val, 0.90 * a_val, a_val])
    else:
        lk_res = _validate_matrix_triple(links, "links")
        if isinstance(lk_res, Err):
            return lk_res
        t12, t23, t31 = lk_res.value

    t12_p = v1 @ t12 @ v2.conj().T
    t23_p = v2 @ t23 @ v3.conj().T
    t31_p = v3 @ t31 @ v1.conj().T

    # Forward word compared against forward baseline & exact conjugation V_1 W_fwd V_1^dag
    w_fwd_base = t12 @ t23 @ t31
    w_fwd_trans = t12_p @ t23_p @ t31_p
    cov_err = float(np.linalg.norm(w_fwd_trans - (v1 @ w_fwd_base @ v1.conj().T), "fro"))
    fwd_diff = abs(_attenuation_observable(w_fwd_base) - _attenuation_observable(w_fwd_trans))

    # Reversed word compared strictly against ITS OWN reversed baseline W_rev = T_31 T_23 T_12
    w_rev_base = t31 @ t23 @ t12
    w_rev_trans = t31_p @ t23_p @ t12_p
    rev_att_diff = abs(_attenuation_observable(w_rev_base) - _attenuation_observable(w_rev_trans))
    rev_wilson_diff = abs(complex(np.trace(w_rev_base)) - complex(np.trace(w_rev_trans)))

    # Unitary curvature vs attenuation diagnostic: I_3 vs diag(-1, -1, 1)
    u_id = np.eye(3, dtype=complex)
    u_half = np.diag([-1.0, -1.0, 1.0]).astype(complex)
    att_vanishes = (
        abs(_attenuation_observable(u_id)) <= 1e-15
        and abs(_attenuation_observable(u_half)) <= 1e-15
    )
    wilson_separates = (
        abs(_wilson_curvature_observable(u_id)) <= 1e-15
        and abs(_wilson_curvature_observable(u_half) - 4.0 / 3.0) <= 1e-15
    )

    return Ok(
        HolonomyGaugeReceipt(
            alpha_unit=a_val,
            su2_loop_trace=tr_su2,
            su2_effective_angle_rad=eff_angle,
            u3_scalar_edge_deficit=1.0 - (a_val**2),
            u3_scalar_loop_deficit=1.0 - (a_val**6),
            forward_covariance_frobenius_err=cov_err,
            u3_nonscalar_forward_diff=fwd_diff,
            u3_nonscalar_reversed_same_word_diff=rev_att_diff,
            u3_nonscalar_reversed_wilson_trace_diff=rev_wilson_diff,
            forward_order_gauge_invariant=(cov_err <= ftol and fwd_diff <= ftol),
            reversed_order_breaks_same_word_gauge=(rev_att_diff > 1e-4 or rev_wilson_diff > 1e-4),
            unitary_attenuation_vanishes_on_half_turn=att_vanishes,
            wilson_trace_distinguishes_half_turn=wilson_separates,
        )
    )


@dataclass(frozen=True, slots=True)
class ReggeTilingReceipt:
    """Receipt for 2D {3,6} equilateral Regge flatness and 3D/4D regular-simplex obstructions."""

    planar_euclidean_tilings: tuple[tuple[int, int], ...]
    unique_triangle_tiling: tuple[int, int]
    valence_6_deficit_rad: float
    valence_5_deficit_rad: float
    valence_7_deficit_rad: float
    isotropy_first_moment_norm: float
    isotropy_second_moment_anisotropy: float
    regular_3d_tetrahedra_per_edge: float
    regular_4d_4simplices_per_hinge: float
    flat_regular_tiling_exists_in_3d_or_4d: bool
    replaces_3d_cosmological_inflation: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ReggeTilingReceipt):
            return False
        return (
            self.planar_euclidean_tilings,
            self.unique_triangle_tiling,
            self.valence_6_deficit_rad,
            self.valence_5_deficit_rad,
            self.valence_7_deficit_rad,
            self.isotropy_first_moment_norm,
            self.isotropy_second_moment_anisotropy,
            self.regular_3d_tetrahedra_per_edge,
            self.regular_4d_4simplices_per_hinge,
            self.flat_regular_tiling_exists_in_3d_or_4d,
            self.replaces_3d_cosmological_inflation,
            self.authority_effect,
        ) == (
            other.planar_euclidean_tilings,
            other.unique_triangle_tiling,
            other.valence_6_deficit_rad,
            other.valence_5_deficit_rad,
            other.valence_7_deficit_rad,
            other.isotropy_first_moment_norm,
            other.isotropy_second_moment_anisotropy,
            other.regular_3d_tetrahedra_per_edge,
            other.regular_4d_4simplices_per_hinge,
            other.flat_regular_tiling_exists_in_3d_or_4d,
            other.replaces_3d_cosmological_inflation,
            other.authority_effect,
        )


def evaluate_regge_planar_tiling() -> Result[ReggeTilingReceipt, DomainError]:
    """Verify 2D {3,6} Regge flatness, 6-fold moment isotropy, and 3D/4D Schlafli obstructions."""
    tilings = tuple(
        (p, q)
        for p in range(3, 15)
        for q in range(3, 15)
        if (p - 2) * (q - 2) == 4
    )
    tri = [t for t in tilings if t[0] == 3]
    if len(tri) != 1 or tri[0] != (3, 6):
        return Err(
            DomainError("TILING_CLASSIFICATION_ERROR", "Failed to isolate {3,6}"),
            refusal=True,
        )

    angle_3 = math.pi / 3.0
    eps_6 = 2.0 * math.pi - 6 * angle_3
    eps_5 = 2.0 * math.pi - 5 * angle_3
    eps_7 = 2.0 * math.pi - 7 * angle_3

    angles = [k * math.pi / 3.0 for k in range(6)]
    mx = sum(math.cos(a) for a in angles) / 6.0
    my = sum(math.sin(a) for a in angles) / 6.0
    ixx = sum(math.cos(a) ** 2 for a in angles) / 6.0
    iyy = sum(math.sin(a) ** 2 for a in angles) / 6.0
    ixy = sum(math.cos(a) * math.sin(a) for a in angles) / 6.0

    q_3d = (2.0 * math.pi) / math.acos(1.0 / 3.0)
    q_4d = (2.0 * math.pi) / math.acos(1.0 / 4.0)
    flat_3d_4d = abs(q_3d - round(q_3d)) < 1e-9 or abs(q_4d - round(q_4d)) < 1e-9

    return Ok(
        ReggeTilingReceipt(
            planar_euclidean_tilings=tilings,
            unique_triangle_tiling=tri[0],
            valence_6_deficit_rad=eps_6,
            valence_5_deficit_rad=eps_5,
            valence_7_deficit_rad=eps_7,
            isotropy_first_moment_norm=math.hypot(mx, my),
            isotropy_second_moment_anisotropy=max(abs(ixx - iyy), abs(ixy)),
            regular_3d_tetrahedra_per_edge=q_3d,
            regular_4d_4simplices_per_hinge=q_4d,
            flat_regular_tiling_exists_in_3d_or_4d=flat_3d_4d,
        )
    )


def landau_holonomy_tiling_receipt(
    hol_receipt: HolonomyGaugeReceipt | None = None,
    til_receipt: ReggeTilingReceipt | None = None,
    *,
    tol: float = 1e-12,
) -> LandauReceipt:
    """Audit stored HolonomyGaugeReceipt and ReggeTilingReceipt without rerunning."""
    hol = hol_receipt
    if hol is None:
        h_res = verify_holonomy_and_gauge_invariance(tol=tol)
        if isinstance(h_res, Ok):
            hol = h_res.value
    til = til_receipt
    if til is None:
        t_res = evaluate_regge_planar_tiling()
        if isinstance(t_res, Ok):
            til = t_res.value

    if hol is None or til is None:
        return LandauReceipt(
            claim_id="HOLONOMY-REGGE-TILING-001",
            invariant="W'_fwd = V_1 W_fwd V_1^dag; planar {3,6} flatness vs 3D/4D obstruction",
            boundary="Non-commuting 3x3 links, Haar U(3) frames, and Euclidean simplices",
            witness="Holonomy or tiling evaluation returned Err",
            falsifier="Reversed word breaks same-word gauge under nontrivial V_i",
            status="FAIL",
            passed=False,
            observations_checked=1,
            observed_value=None,
            tolerance=tol,
            evidence_kind="numerical_evaluation",
            input_summary="holonomy or tiling failed",
            assumptions=("Attenuation Tr(I - U^dag U)/3 is distinct from unitary curvature",),
        )

    ok = (
        hol.forward_order_gauge_invariant
        and hol.forward_covariance_frobenius_err <= tol
        and hol.reversed_order_breaks_same_word_gauge
        and hol.unitary_attenuation_vanishes_on_half_turn
        and hol.wilson_trace_distinguishes_half_turn
        and not til.flat_regular_tiling_exists_in_3d_or_4d
    )
    status: GateStatus = "PASS" if ok else "FAIL"
    return LandauReceipt(
        claim_id="HOLONOMY-REGGE-TILING-001",
        invariant=(
            "T'_{12} T'_{23} T'_{31} = V_1 (T_{12} T_{23} T_{31}) V_1^dag; "
            "unitarity attenuation vanishes on SU(3) while Wilson trace detects diag(-1,-1,1)"
        ),
        boundary=(
            "Non-commuting 3x3 link matrices and Haar U(3) gauge frames; each word compared "
            "against its own untransformed baseline; 2D {3,6} equilateral triangulation"
        ),
        witness=(
            f"cov_fro_err={hol.forward_covariance_frobenius_err:.3e} <= {tol:.1e}, "
            f"rev_same_word_diff={hol.u3_nonscalar_reversed_same_word_diff:.4e}"
        ),
        falsifier=(
            "Reversed word T'_{31} T'_{23} T'_{12} differs from T_{31} T_{23} T_{12} under "
            "nontrivial V_i (0 under V_i=I); 3D/4D regular simplices give 5.104 and 4.767"
        ),
        status=status,
        passed=(status == "PASS"),
        observations_checked=5,
        observed_value=hol.forward_covariance_frobenius_err,
        tolerance=tol,
        evidence_kind="hybrid_exact_and_numerical",
        input_summary=f"alpha_unit={hol.alpha_unit:.6f}",
        assumptions=(
            "Tr(I - U^dag U)/3 measures non-unitary attenuation, not unitary curvature",
            "Conjugacy-sensitive loop observables (such as Tr U) are needed on unitary holonomies",
        ),
    )


__all__ = [
    "EDGE_DEFICIT_N3",
    "HolonomyGaugeReceipt",
    "LOOP_DEFICIT_N3",
    "ReggeTilingReceipt",
    "TRANSPORT_AMPLITUDE_N3",
    "TransportAmplitudeReceipt",
    "evaluate_regge_planar_tiling",
    "evaluate_transport_amplitude",
    "landau_holonomy_tiling_receipt",
    "random_haar_unitary",
    "verify_holonomy_and_gauge_invariance",
]

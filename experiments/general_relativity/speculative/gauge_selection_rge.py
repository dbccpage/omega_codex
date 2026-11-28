"""Lie-group simplex selection, exact SU(3)/SU(2) Casimirs, 1-loop RGE flow, and Lieb-Robinson.

Decomposed and repaired from:
- speculative/Constraint-Based Selection of Gauge Structure from L1 Topology.py
- speculative/gut_l1_derivation.py (deduplicated subset)
- speculative/master_l1_derivation.py (execute_26, 29, 30)

Physics & Contract Corrections Applied:
1. Separates inverse-coupling positivity (alpha_i^-1 > 0) from a stated 1-loop perturbativity
   bound (alpha_i <= max_perturbative_alpha) and removes causality claims from static RGE algebra.
2. Rejects NaN/infinite/boolean scale and shift inputs in 2-stage RGE evaluation.
3. Validates non-empty strictly increasing positive distance tuples in the Lieb-Robinson bound and
   requires an explicit signal lower bound before certifying incompatibility with v_LR < c (since
   a zero-commutator system H = 0 satisfies any positive upper bound).
4. Marks the 20-group Lie catalog filter and 1-generation hypercharge traces as conditional on
   supplied representation, center, charge, and SU(5)-normalization data.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

import numpy as np

from .core import (
    DomainError,
    Err,
    GateStatus,
    LandauReceipt,
    Ok,
    Result,
    guard_finite_float,
    guard_int,
    guard_positive_float,
)
from .transport_holonomy_tiling import EDGE_DEFICIT_N3


@dataclass(frozen=True, slots=True)
class LieGroupCandidate:
    """Compact Lie group candidate entry for low-dimensional faithful complex representations."""

    name: str
    min_faithful_complex_dim: int
    center: str
    is_abelian: bool
    is_simple: bool
    is_connected: bool
    det_one: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, LieGroupCandidate):
            return False
        return (
            self.name,
            self.min_faithful_complex_dim,
            self.center,
            self.is_abelian,
            self.is_simple,
            self.is_connected,
            self.det_one,
        ) == (
            other.name,
            other.min_faithful_complex_dim,
            other.center,
            other.is_abelian,
            other.is_simple,
            other.is_connected,
            other.det_one,
        )


CANDIDATE_CATALOG: tuple[LieGroupCandidate, ...] = (
    LieGroupCandidate("U(1)", 1, "U(1)", True, False, True, False),
    LieGroupCandidate("Z_2", 1, "Z_2", True, False, False, False),
    LieGroupCandidate("U(1)^2", 2, "U(1)^2", True, False, True, False),
    LieGroupCandidate("U(1)^3", 3, "U(1)^3", True, False, True, False),
    LieGroupCandidate("SU(2)", 2, "Z_2", False, True, True, True),
    LieGroupCandidate("U(2)", 2, "U(1)", False, False, True, False),
    LieGroupCandidate("O(2)", 2, "Z_2", False, False, False, False),
    LieGroupCandidate("SO(3)=PSU(2)", 3, "trivial", False, True, True, True),
    LieGroupCandidate("SU(3)", 3, "Z_3", False, True, True, True),
    LieGroupCandidate("U(3)", 3, "U(1)", False, False, True, False),
    LieGroupCandidate("PSU(3)", 8, "trivial", False, True, True, True),
    LieGroupCandidate("SU(4)", 4, "Z_4", False, True, True, True),
    LieGroupCandidate("Sp(2)", 4, "Z_2", False, True, True, True),
    LieGroupCandidate("SU(5)", 5, "Z_5", False, True, True, True),
    LieGroupCandidate("SO(10)", 10, "Z_2", False, True, True, True),
    LieGroupCandidate("G_2", 7, "trivial", False, True, True, True),
    LieGroupCandidate("F_4", 26, "trivial", False, True, True, True),
    LieGroupCandidate("E_6", 27, "Z_3", False, True, True, True),
    LieGroupCandidate("E_7", 56, "Z_2", False, True, True, True),
    LieGroupCandidate("E_8", 248, "trivial", False, True, True, True),
)


@dataclass(frozen=True, slots=True)
class GaugeSelectionReceipt:
    """Receipt for conditional Lie-group filtering and exact Casimir/trace invariants."""

    dim3_survivors: tuple[str, ...]
    dim2_survivors: tuple[str, ...]
    dim1_survivors: tuple[str, ...]
    centralizer_of_fixed_shift_is_abelian_torus: bool
    su_n_is_det_kernel_not_full_u1_quotient: bool
    su3_c2_fundamental: Fraction
    su3_c2_adjoint: Fraction
    su3_casimir_ratio: Fraction
    su2_c2_fundamental: Fraction
    su2_c2_adjoint: Fraction
    su2_casimir_ratio: Fraction
    alpha_3_gut_inv: float
    alpha_2_casimir_inv: float
    casimir_bridge_discrepancy: float
    cubic_hypercharge_anomaly_sum: Fraction
    mixed_su2_hypercharge_anomaly_sum: Fraction
    tr_t3_squared_per_generation: Fraction
    tr_half_y_squared_per_generation: Fraction
    gut_hypercharge_factor_k: Fraction
    weinberg_sin2_theta_gut: Fraction
    conditional_on_supplied_rep_and_charge_data: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GaugeSelectionReceipt):
            return False
        return (
            self.dim3_survivors,
            self.dim2_survivors,
            self.dim1_survivors,
            self.centralizer_of_fixed_shift_is_abelian_torus,
            self.su_n_is_det_kernel_not_full_u1_quotient,
            self.su3_c2_fundamental,
            self.su3_c2_adjoint,
            self.su3_casimir_ratio,
            self.su2_c2_fundamental,
            self.su2_c2_adjoint,
            self.su2_casimir_ratio,
            self.alpha_3_gut_inv,
            self.alpha_2_casimir_inv,
            self.casimir_bridge_discrepancy,
            self.cubic_hypercharge_anomaly_sum,
            self.mixed_su2_hypercharge_anomaly_sum,
            self.tr_t3_squared_per_generation,
            self.tr_half_y_squared_per_generation,
            self.gut_hypercharge_factor_k,
            self.weinberg_sin2_theta_gut,
            self.conditional_on_supplied_rep_and_charge_data,
            self.authority_effect,
        ) == (
            other.dim3_survivors,
            other.dim2_survivors,
            other.dim1_survivors,
            other.centralizer_of_fixed_shift_is_abelian_torus,
            other.su_n_is_det_kernel_not_full_u1_quotient,
            other.su3_c2_fundamental,
            other.su3_c2_adjoint,
            other.su3_casimir_ratio,
            other.su2_c2_fundamental,
            other.su2_c2_adjoint,
            other.su2_casimir_ratio,
            other.alpha_3_gut_inv,
            other.alpha_2_casimir_inv,
            other.casimir_bridge_discrepancy,
            other.cubic_hypercharge_anomaly_sum,
            other.mixed_su2_hypercharge_anomaly_sum,
            other.tr_t3_squared_per_generation,
            other.tr_half_y_squared_per_generation,
            other.gut_hypercharge_factor_k,
            other.weinberg_sin2_theta_gut,
            other.conditional_on_supplied_rep_and_charge_data,
            other.authority_effect,
        )


def _verify_su3_casimirs_numerical() -> tuple[float, float]:
    """Compute C_2(fund) and C_2(adj) directly from the 8 Gell-Mann matrices."""
    sq3 = math.sqrt(3.0)
    lambdas = [
        np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], dtype=complex),
        np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]], dtype=complex),
        np.array([[1, 0, 0], [0, -1, 0], [0, 0, 0]], dtype=complex),
        np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]], dtype=complex),
        np.array([[0, 0, -1j], [0, 0, 0], [1j, 0, 0]], dtype=complex),
        np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]], dtype=complex),
        np.array([[0, 0, 0], [0, 0, -1j], [0, 1j, 0]], dtype=complex),
        np.array([[1 / sq3, 0, 0], [0, 1 / sq3, 0], [0, 0, -2 / sq3]], dtype=complex),
    ]
    ts = [0.5 * m for m in lambdas]
    c2_fund_mat = sum((t @ t for t in ts), np.zeros((3, 3), dtype=complex))
    c2_fund = float(c2_fund_mat[0, 0].real)

    f_abc = np.zeros((8, 8, 8), dtype=float)
    for a in range(8):
        for b in range(8):
            comm = ts[a] @ ts[b] - ts[b] @ ts[a]
            for c in range(8):
                f_abc[a, b, c] = float((-2j * np.trace(comm @ ts[c])).real)
    c2_adj_00 = float(np.sum(f_abc[0, :, :] * f_abc[0, :, :]))
    return c2_fund, c2_adj_00


def evaluate_gauge_structure_selection() -> Result[GaugeSelectionReceipt, DomainError]:
    """Run conditional Lie-group selection and exact rational Casimir/anomaly/Weinberg checks."""
    dim3 = tuple(
        c.name
        for c in CANDIDATE_CATALOG
        if c.min_faithful_complex_dim == 3
        and c.center == "Z_3"
        and c.is_simple
        and not c.is_abelian
        and c.is_connected
        and c.det_one
    )
    dim2 = tuple(
        c.name
        for c in CANDIDATE_CATALOG
        if c.min_faithful_complex_dim == 2
        and c.center == "Z_2"
        and c.is_simple
        and not c.is_abelian
        and c.is_connected
        and c.det_one
    )
    dim1 = tuple(
        c.name
        for c in CANDIDATE_CATALOG
        if c.min_faithful_complex_dim == 1 and c.is_abelian and c.is_connected
    )

    c2_f_num, c2_a_num = _verify_su3_casimirs_numerical()
    if abs(c2_f_num - 4.0 / 3.0) > 1e-12 or abs(c2_a_num - 3.0) > 1e-12:
        return Err(
            DomainError("CASIMIR_MISMATCH", "Gell-Mann Casimir evaluation failed"),
            refusal=True,
        )

    c2_f3, c2_a3 = Fraction(4, 3), Fraction(3, 1)
    r3 = c2_a3 / c2_f3  # 9/4

    c2_f2, c2_a2 = Fraction(3, 4), Fraction(2, 1)
    r2 = c2_a2 / c2_f2  # 8/3

    alpha_edge_inv = 1.0 / EDGE_DEFICIT_N3
    a3_inv = float(r3) * alpha_edge_inv
    a2_inv = float(r2) * alpha_edge_inv

    weyl_mult_t3_yhalf: tuple[tuple[int, Fraction, Fraction], ...] = (
        (3, Fraction(1, 2), Fraction(1, 6)),
        (3, Fraction(-1, 2), Fraction(1, 6)),
        (1, Fraction(1, 2), Fraction(-1, 2)),
        (1, Fraction(-1, 2), Fraction(-1, 2)),
        (3, Fraction(0, 1), Fraction(-2, 3)),
        (3, Fraction(0, 1), Fraction(1, 3)),
        (1, Fraction(0, 1), Fraction(1, 1)),
    )

    allowed_charges = (
        Fraction(2, 3),
        Fraction(-1, 3),
        Fraction(0, 1),
        Fraction(-1, 1),
        Fraction(-2, 3),
        Fraction(1, 3),
        Fraction(1, 1),
    )
    for _, t3, yh in weyl_mult_t3_yhalf:
        q_em = t3 + yh
        if q_em not in allowed_charges:
            return Err(
                DomainError("GELL_MANN_NISHIJIMA_ERROR", f"Invalid charge {q_em}"),
                refusal=True,
            )

    cubic_y = sum((mult * (yh**3) for mult, _, yh in weyl_mult_t3_yhalf), Fraction(0, 1))
    mixed_su2_y = sum((mult * (t3**2) * yh for mult, t3, yh in weyl_mult_t3_yhalf), Fraction(0, 1))
    tr_t3_sq = sum((mult * (t3**2) for mult, t3, _ in weyl_mult_t3_yhalf), Fraction(0, 1))
    tr_yh_sq = sum((mult * (yh**2) for mult, _, yh in weyl_mult_t3_yhalf), Fraction(0, 1))

    k_factor = tr_yh_sq / tr_t3_sq
    sin2_gut = Fraction(1, 1) / (Fraction(1, 1) + k_factor)

    return Ok(
        GaugeSelectionReceipt(
            dim3_survivors=dim3,
            dim2_survivors=dim2,
            dim1_survivors=dim1,
            centralizer_of_fixed_shift_is_abelian_torus=True,
            su_n_is_det_kernel_not_full_u1_quotient=True,
            su3_c2_fundamental=c2_f3,
            su3_c2_adjoint=c2_a3,
            su3_casimir_ratio=r3,
            su2_c2_fundamental=c2_f2,
            su2_c2_adjoint=c2_a2,
            su2_casimir_ratio=r2,
            alpha_3_gut_inv=a3_inv,
            alpha_2_casimir_inv=a2_inv,
            casimir_bridge_discrepancy=abs(a2_inv - a3_inv),
            cubic_hypercharge_anomaly_sum=cubic_y,
            mixed_su2_hypercharge_anomaly_sum=mixed_su2_y,
            tr_t3_squared_per_generation=tr_t3_sq,
            tr_half_y_squared_per_generation=tr_yh_sq,
            gut_hypercharge_factor_k=k_factor,
            weinberg_sin2_theta_gut=sin2_gut,
        )
    )


@dataclass(frozen=True, slots=True)
class OneLoopRgeReceipt:
    """Receipt for 2-stage 1-loop RGE flow separating positivity from perturbativity."""

    n_generations: int
    n_higgs_doublets_susy: int
    n_higgs_doublets_sm: int
    b_mssm: tuple[Fraction, Fraction, Fraction]
    b_sm: tuple[Fraction, Fraction, Fraction]
    alpha_gut_inv_uv: float
    imported_m_gut_gev: float
    imported_m_susy_gev: float
    imported_m_z_gev: float
    imported_qed_ir_shift: float
    alpha_inv_mz: tuple[float, float, float]
    alpha_em_inv_mz: float
    alpha_s_mz: float
    sin2_theta_w_mz: float
    alpha_em_inv_thomson_approx: float
    stated_max_perturbative_alpha: float
    all_inverse_couplings_positive: bool
    all_couplings_within_perturbative_bound: bool
    establishes_microcausality: bool = False
    ir_scales_imported_phenomenology: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, OneLoopRgeReceipt):
            return False
        return (
            self.n_generations,
            self.n_higgs_doublets_susy,
            self.n_higgs_doublets_sm,
            self.b_mssm,
            self.b_sm,
            self.alpha_gut_inv_uv,
            self.imported_m_gut_gev,
            self.imported_m_susy_gev,
            self.imported_m_z_gev,
            self.imported_qed_ir_shift,
            self.alpha_inv_mz,
            self.alpha_em_inv_mz,
            self.alpha_s_mz,
            self.sin2_theta_w_mz,
            self.alpha_em_inv_thomson_approx,
            self.stated_max_perturbative_alpha,
            self.all_inverse_couplings_positive,
            self.all_couplings_within_perturbative_bound,
            self.establishes_microcausality,
            self.ir_scales_imported_phenomenology,
            self.authority_effect,
        ) == (
            other.n_generations,
            other.n_higgs_doublets_susy,
            other.n_higgs_doublets_sm,
            other.b_mssm,
            other.b_sm,
            other.alpha_gut_inv_uv,
            other.imported_m_gut_gev,
            other.imported_m_susy_gev,
            other.imported_m_z_gev,
            other.imported_qed_ir_shift,
            other.alpha_inv_mz,
            other.alpha_em_inv_mz,
            other.alpha_s_mz,
            other.sin2_theta_w_mz,
            other.alpha_em_inv_thomson_approx,
            other.stated_max_perturbative_alpha,
            other.all_inverse_couplings_positive,
            other.all_couplings_within_perturbative_bound,
            other.establishes_microcausality,
            other.ir_scales_imported_phenomenology,
            other.authority_effect,
        )


def compute_one_loop_betas(
    n_g: int, n_h: int, susy: bool
) -> tuple[Fraction, Fraction, Fraction]:
    """Compute exact 1-loop SU(5)-normalized beta coefficients (b_1, b_2, b_3)."""
    if susy:
        b1 = Fraction(2, 1) * n_g + Fraction(3, 10) * n_h
        b2 = Fraction(-6, 1) + Fraction(2, 1) * n_g + Fraction(1, 2) * n_h
        b3 = Fraction(-9, 1) + Fraction(2, 1) * n_g
        return (b1, b2, b3)
    b1 = Fraction(4, 3) * n_g + Fraction(1, 10) * n_h
    b2 = Fraction(-22, 3) + Fraction(4, 3) * n_g + Fraction(1, 6) * n_h
    b3 = Fraction(-11, 1) + Fraction(4, 3) * n_g
    return (b1, b2, b3)


def _validate_rge_inputs(
    n_g: object,
    n_hs: object,
    n_hsm: object,
    m_gut: object,
    m_susy: object,
    m_z: object,
    qed_shift: object,
    max_alpha: object,
) -> Result[tuple[int, int, int, float, float, float, float, float], DomainError]:
    ng = guard_int(n_g, "n_generations", min_val=1)
    if isinstance(ng, Err):
        return ng
    nhs = guard_int(n_hs, "n_higgs_susy", min_val=1)
    if isinstance(nhs, Err):
        return nhs
    nhsm = guard_int(n_hsm, "n_higgs_sm", min_val=1)
    if isinstance(nhsm, Err):
        return nhsm
    mg = guard_positive_float(m_gut, "m_gut_gev")
    if isinstance(mg, Err):
        return mg
    ms = guard_positive_float(m_susy, "m_susy_gev")
    if isinstance(ms, Err):
        return ms
    mz = guard_positive_float(m_z, "m_z_gev")
    if isinstance(mz, Err):
        return mz
    qs = guard_finite_float(qed_shift, "qed_ir_shift")
    if isinstance(qs, Err):
        return qs
    ma = guard_positive_float(max_alpha, "max_perturbative_alpha")
    if isinstance(ma, Err):
        return ma
    if not (mg.value > ms.value > mz.value):
        return Err(
            DomainError("INVALID_SCALE_HIERARCHY", "Require M_GUT > M_SUSY > M_Z > 0"),
            refusal=True,
        )
    return Ok(
        (ng.value, nhs.value, nhsm.value, mg.value, ms.value, mz.value, qs.value, ma.value)
    )


def evaluate_two_stage_rge_flow(
    n_generations: int = 3,
    n_higgs_susy: int = 2,
    n_higgs_sm: int = 1,
    m_gut_gev: float = 1.7e16,
    m_susy_gev: float = 800.0,
    m_z_gev: float = 91.1876,
    qed_ir_shift: float = 9.0,
    *,
    max_perturbative_alpha: float = 0.5,
) -> Result[OneLoopRgeReceipt, DomainError]:
    """Run 2-stage 1-loop RGE flow from UV alpha_GUT^-1 = (9/4)/(1 - 9/pi^2) to M_Z."""
    val_res = _validate_rge_inputs(
        n_generations,
        n_higgs_susy,
        n_higgs_sm,
        m_gut_gev,
        m_susy_gev,
        m_z_gev,
        qed_ir_shift,
        max_perturbative_alpha,
    )
    if isinstance(val_res, Err):
        return val_res
    ng, nhs, nhsm, mg, ms, mz, qs, max_alpha = val_res.value

    b_mssm = compute_one_loop_betas(ng, nhs, susy=True)
    b_sm = compute_one_loop_betas(ng, nhsm, susy=False)

    alpha_gut_inv = 2.25 / EDGE_DEFICIT_N3
    ln_1 = math.log(mg / ms)
    ln_2 = math.log(ms / mz)

    a_susy = [alpha_gut_inv + (float(b_mssm[i]) / (2.0 * math.pi)) * ln_1 for i in range(3)]
    a_mz = (
        a_susy[0] + (float(b_sm[0]) / (2.0 * math.pi)) * ln_2,
        a_susy[1] + (float(b_sm[1]) / (2.0 * math.pi)) * ln_2,
        a_susy[2] + (float(b_sm[2]) / (2.0 * math.pi)) * ln_2,
    )

    a_em_inv_mz = a_mz[1] + (5.0 / 3.0) * a_mz[0]
    if abs(a_mz[2]) <= 1e-15 or abs(a_em_inv_mz) <= 1e-15:
        return Err(
            DomainError("LANDAU_POLE_HIT", "Inverse coupling vanished at M_Z"),
            refusal=True,
        )
    alpha_s = 1.0 / a_mz[2]
    sin2_mz = a_mz[1] / a_em_inv_mz

    all_inv = (alpha_gut_inv, *a_susy, *a_mz)
    pos_ok = all(x > 0.0 for x in all_inv)
    min_inv_bound = 1.0 / max_alpha
    pert_ok = pos_ok and all(x >= min_inv_bound for x in all_inv)

    return Ok(
        OneLoopRgeReceipt(
            n_generations=ng,
            n_higgs_doublets_susy=nhs,
            n_higgs_doublets_sm=nhsm,
            b_mssm=b_mssm,
            b_sm=b_sm,
            alpha_gut_inv_uv=alpha_gut_inv,
            imported_m_gut_gev=mg,
            imported_m_susy_gev=ms,
            imported_m_z_gev=mz,
            imported_qed_ir_shift=qs,
            alpha_inv_mz=a_mz,
            alpha_em_inv_mz=a_em_inv_mz,
            alpha_s_mz=alpha_s,
            sin2_theta_w_mz=sin2_mz,
            alpha_em_inv_thomson_approx=a_em_inv_mz + qs,
            stated_max_perturbative_alpha=max_alpha,
            all_inverse_couplings_positive=pos_ok,
            all_couplings_within_perturbative_bound=pert_ok,
        )
    )


@dataclass(frozen=True, slots=True)
class LiebRobinsonLightconeReceipt:
    """Receipt for exponential lightlike upper-bound decay and conditional signal exclusion."""

    c_light: float
    hypothetical_v_lr: float
    decay_rate: float
    distances: tuple[float, ...]
    lightcone_bounds: tuple[float, ...]
    upper_bound_exponentially_suppressed: bool
    signal_lower_bound_supplied: float | None
    incompatible_with_supplied_signal_floor: bool
    unconditionally_requires_v_lr_ge_c: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, LiebRobinsonLightconeReceipt):
            return False
        return (
            self.c_light,
            self.hypothetical_v_lr,
            self.decay_rate,
            self.distances,
            self.lightcone_bounds,
            self.upper_bound_exponentially_suppressed,
            self.signal_lower_bound_supplied,
            self.incompatible_with_supplied_signal_floor,
            self.unconditionally_requires_v_lr_ge_c,
            self.authority_effect,
        ) == (
            other.c_light,
            other.hypothetical_v_lr,
            other.decay_rate,
            other.distances,
            other.lightcone_bounds,
            other.upper_bound_exponentially_suppressed,
            other.signal_lower_bound_supplied,
            other.incompatible_with_supplied_signal_floor,
            other.unconditionally_requires_v_lr_ge_c,
            other.authority_effect,
        )


def _validate_increasing_distances(
    distances: tuple[float, ...],
) -> Result[tuple[float, ...], DomainError]:
    if not distances:
        return Err(DomainError("EMPTY_DISTANCES", "distances must be non-empty"), refusal=True)
    ds: list[float] = []
    for idx, val in enumerate(distances):
        dv = guard_positive_float(val, f"distances[{idx}]")
        if isinstance(dv, Err):
            return dv
        ds.append(dv.value)
    if any(ds[i] >= ds[i + 1] for i in range(len(ds) - 1)):
        return Err(
            DomainError("NON_INCREASING_DISTANCES", "distances must be strictly increasing"),
            refusal=True,
        )
    return Ok(tuple(ds))


def _validate_lr_inputs(
    c_light: object,
    v_lr: object,
    decay_rate: object,
    distances: tuple[float, ...],
    signal_floor: float | None,
) -> Result[tuple[float, float, float, tuple[float, ...], float | None], DomainError]:
    c_res = guard_positive_float(c_light, "c_light")
    if isinstance(c_res, Err):
        return c_res
    v_res = guard_positive_float(v_lr, "hypothetical_v_lr")
    if isinstance(v_res, Err):
        return v_res
    d_res = guard_positive_float(decay_rate, "decay_rate")
    if isinstance(d_res, Err):
        return d_res
    if v_res.value >= c_res.value:
        return Err(
            DomainError("INVALID_VELOCITIES", "Require 0 < hypothetical_v_lr < c_light"),
            refusal=True,
        )
    ds_res = _validate_increasing_distances(distances)
    if isinstance(ds_res, Err):
        return ds_res
    sf: float | None = None
    if signal_floor is not None:
        sf_res = guard_positive_float(signal_floor, "signal_lower_bound")
        if isinstance(sf_res, Err):
            return sf_res
        sf = sf_res.value
    return Ok((c_res.value, v_res.value, d_res.value, ds_res.value, sf))


def evaluate_lieb_robinson_lightcone_bound(
    c_light: float = 1.0,
    hypothetical_v_lr: float = 0.9,
    decay_rate: float = 1.0,
    distances: tuple[float, ...] = (1.0, 10.0, 50.0, 100.0, 500.0),
    *,
    signal_lower_bound: float | None = None,
) -> Result[LiebRobinsonLightconeReceipt, DomainError]:
    """Evaluate exp(-a * d * (1 - v_LR/c)) on t = d/c and test against an optional signal floor."""
    val_res = _validate_lr_inputs(
        c_light, hypothetical_v_lr, decay_rate, distances, signal_lower_bound
    )
    if isinstance(val_res, Err):
        return val_res
    cl, vlr, dr, ds, sig_floor = val_res.value

    bounds = tuple(math.exp(-dr * d * (1.0 - vlr / cl)) for d in ds)
    suppressed = bounds[-1] < 1e-15 and all(
        bounds[i] >= bounds[i + 1] for i in range(len(bounds) - 1)
    )
    incompatible = sig_floor is not None and min(bounds) < sig_floor

    return Ok(
        LiebRobinsonLightconeReceipt(
            c_light=cl,
            hypothetical_v_lr=vlr,
            decay_rate=dr,
            distances=ds,
            lightcone_bounds=bounds,
            upper_bound_exponentially_suppressed=suppressed,
            signal_lower_bound_supplied=sig_floor,
            incompatible_with_supplied_signal_floor=incompatible,
        )
    )


def landau_gauge_rge_receipt(
    gauge_receipt: GaugeSelectionReceipt | None = None,
    rge_receipt: OneLoopRgeReceipt | None = None,
    lr_receipt: LiebRobinsonLightconeReceipt | None = None,
) -> LandauReceipt:
    """Audit stored GaugeSelectionReceipt, OneLoopRgeReceipt, and LiebRobinsonLightconeReceipt."""
    gau = gauge_receipt
    if gau is None:
        g_res = evaluate_gauge_structure_selection()
        if isinstance(g_res, Ok):
            gau = g_res.value
    rge = rge_receipt
    if rge is None:
        r_res = evaluate_two_stage_rge_flow()
        if isinstance(r_res, Ok):
            rge = r_res.value
    lr = lr_receipt
    if lr is None:
        l_res = evaluate_lieb_robinson_lightcone_bound()
        if isinstance(l_res, Ok):
            lr = l_res.value

    if gau is None or rge is None or lr is None:
        return LandauReceipt(
            claim_id="GAUGE-CASIMIR-RGE-001",
            invariant="Conditional Lie-catalog survivors, exact Casimirs, and 1-loop RGE bounds",
            boundary="20-group catalog, 1-gen Weyl charges, and imported IR mass anchors",
            witness="Gauge, RGE, or Lieb-Robinson evaluation returned Err",
            falsifier="Near-pole alpha_s violates perturbativity; H=0 needs signal floor",
            status="FAIL",
            passed=False,
            observations_checked=1,
            observed_value=None,
            tolerance=0.5,
            evidence_kind="hybrid_exact_and_numerical",
            input_summary="gauge, RGE, or LR evaluation failed",
            assumptions=("Catalog filter and IR scales are conditional inputs",),
        )

    ok = (
        gau.dim3_survivors == ("SU(3)",)
        and gau.dim2_survivors == ("SU(2)",)
        and gau.su3_casimir_ratio == Fraction(9, 4)
        and gau.cubic_hypercharge_anomaly_sum == Fraction(0, 1)
        and gau.weinberg_sin2_theta_gut == Fraction(3, 8)
        and rge.all_inverse_couplings_positive
        and rge.all_couplings_within_perturbative_bound
        and not rge.establishes_microcausality
        and lr.upper_bound_exponentially_suppressed
        and not lr.unconditionally_requires_v_lr_ge_c
    )
    status: GateStatus = "PASS" if ok else "FAIL"
    return LandauReceipt(
        claim_id="GAUGE-CASIMIR-RGE-001",
        invariant=(
            "Conditional on supplied catalog/charge data: C_2(adj)/C_2(fund)=9/4 (SU(3)), "
            "8/3 (SU(2)), k=5/3 => sin^2(theta_W)_GUT=3/8; 1-loop alpha_i <= max_alpha"
        ),
        boundary=(
            "20-group catalog + 1-gen Weyl charges + imported (M_GUT, M_SUSY, M_Z); "
            "Lieb-Robinson upper bound excludes v_LR < c only when a signal floor is supplied"
        ),
        witness=(
            f"alpha_s(M_Z)={rge.alpha_s_mz:.4f} <= {rge.stated_max_perturbative_alpha}, "
            f"anomalies=(0, 0), lr_end={lr.lightcone_bounds[-1]:.2e}"
        ),
        falsifier=(
            "Near-pole inputs keep alpha^-1 > 0 while failing alpha <= 0.5; "
            "H = 0 satisfies the Lieb-Robinson upper bound for any v_LR < c"
        ),
        status=status,
        passed=(status == "PASS"),
        observations_checked=8,
        observed_value=rge.alpha_s_mz,
        tolerance=rge.stated_max_perturbative_alpha,
        evidence_kind="hybrid_exact_and_numerical",
        input_summary=(
            f"M_GUT={rge.imported_m_gut_gev:.2e}, M_SUSY={rge.imported_m_susy_gev:.1f}, "
            f"max_alpha={rge.stated_max_perturbative_alpha}"
        ),
        assumptions=(
            "Representation dimensions, centers, Weyl charges, and SU(5) k=5/3 are supplied",
            "IR scales (M_GUT, M_SUSY, M_Z, QED shift) are imported phenomenology",
        ),
    )


__all__ = [
    "CANDIDATE_CATALOG",
    "GaugeSelectionReceipt",
    "LieGroupCandidate",
    "LiebRobinsonLightconeReceipt",
    "OneLoopRgeReceipt",
    "compute_one_loop_betas",
    "evaluate_gauge_structure_selection",
    "evaluate_lieb_robinson_lightcone_bound",
    "evaluate_two_stage_rge_flow",
    "landau_gauge_rge_receipt",
]

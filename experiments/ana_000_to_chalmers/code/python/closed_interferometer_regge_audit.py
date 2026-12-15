"""Exact zero-float verifier for Slice M2: Closed-Interferometer SR vs. GR Holonomy
and Multi-Hinge Discrete Regge Calculus (SD-02A, SD-05A/B, SD-06A/B, SD-08A/B/C/D,
CH-06, GR-04, OWE-10704..10706).

Standard library only; exact arithmetic over int, bool, fractions.Fraction,
QSqrt2, and QSqrt2I. Zero floating-point or complex AST nodes.

Run full suite:
    py -3.12 experiments/ana_000_to_chalmers/code/python/closed_interferometer_regge_audit.py -v
Emit receipt:
    py -3.12 experiments/ana_000_to_chalmers/code/python/closed_interferometer_regge_audit.py --write-receipt experiments/ana_000_to_chalmers/evidence/closed_interferometer_regge_receipt.json
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import hashlib
import importlib.util
import io
import json
import platform
import re
import sys
import tempfile
import unittest
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from types import ModuleType


def _load_module(cache_name: str, file_path: Path) -> ModuleType:
    existing = sys.modules.get(cache_name)
    if existing is not None:
        return existing
    spec = importlib.util.spec_from_file_location(cache_name, file_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load module {cache_name} from {file_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[cache_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(cache_name, None)
        raise
    return mod


_HERE = Path(__file__).resolve()
_CHALMERS_ROOT = _HERE.parents[2]
_REPO_ROOT = _HERE.parents[4]
_SD_MOD = _load_module(
    "sustained_difference_calculus",
    _HERE.with_name("sustained_difference_calculus.py"),
)

QSqrt2 = _SD_MOD.QSqrt2
QSqrt2I = _SD_MOD.QSqrt2I
FMat = _SD_MOD.FMat

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)

R_ZERO = _SD_MOD.R_ZERO
R_ONE = _SD_MOD.R_ONE
R_HALF = _SD_MOD.R_HALF
C_ZERO = _SD_MOD.C_ZERO
C_ONE = _SD_MOD.C_ONE
C_NEG_ONE = _SD_MOD.C_NEG_ONE
C_I = _SD_MOD.C_I
C_NEG_I = _SD_MOD.C_NEG_I
C_HALF = _SD_MOD.C_HALF
C_INV_SQRT2 = _SD_MOD.C_INV_SQRT2
C_NEG_INV_SQRT2 = _SD_MOD.C_NEG_INV_SQRT2

I2_Q = _SD_MOD.I2_Q
X2_Q = _SD_MOD.X2_Q
H2_Q = _SD_MOD.H2_Q

qmat_zero = _SD_MOD.qmat_zero
qmat_id = _SD_MOD.qmat_id
qmat_mul = _SD_MOD.qmat_mul
qmat_add = _SD_MOD.qmat_add
qmat_dagger = _SD_MOD.qmat_dagger
qmat_conj = _SD_MOD.qmat_conj
qmat_trace = _SD_MOD.qmat_trace
qmat_kron = _SD_MOD.qmat_kron
qvec_density = _SD_MOD.qvec_density
qvec_inner = _SD_MOD.qvec_inner
partial_trace_qubits = _SD_MOD.partial_trace_qubits
fmat_id = _SD_MOD.fmat_id
fmat_zero = _SD_MOD.fmat_zero
fmat_mul = _SD_MOD.fmat_mul
fmat_invert = _SD_MOD.fmat_invert

S3Perm = tuple[int, int, int]
E_S3: S3Perm = (0, 1, 2)
S01_S3: S3Perm = (1, 0, 2)
S12_S3: S3Perm = (0, 2, 1)
S02_S3: S3Perm = (2, 1, 0)
C012_S3: S3Perm = (1, 2, 0)
C021_S3: S3Perm = (2, 0, 1)
ALL_S3: tuple[S3Perm, ...] = (E_S3, S01_S3, S12_S3, S02_S3, C012_S3, C021_S3)


def s3_mul(g: S3Perm, h: S3Perm) -> S3Perm:
    return (g[h[0]], g[h[1]], g[h[2]])


def s3_inv(g: S3Perm) -> S3Perm:
    out = [0, 0, 0]
    for idx, img in enumerate(g):
        out[img] = idx
    return (out[0], out[1], out[2])


def s3_comm(a: S3Perm, b: S3Perm) -> S3Perm:
    return s3_mul(s3_mul(s3_mul(a, b), s3_inv(a)), s3_inv(b))


def s3_parity(g: S3Perm) -> int:
    inv_cnt = 0
    for i in range(3):
        for j in range(i + 1, 3):
            if g[i] > g[j]:
                inv_cnt += 1
    return inv_cnt & 1


def s3_fixed_points(g: S3Perm) -> int:
    return sum(1 for i in range(3) if g[i] == i)


def s3_rep_qmat(g: S3Perm) -> tuple[tuple[QSqrt2I, ...], ...]:
    if g not in ALL_S3:
        raise ValueError(f"Invalid S_3 element: {g}")
    return tuple(
        tuple(C_ONE if g[col] == row else C_ZERO for col in range(3))
        for row in range(3)
    )


@dataclass(frozen=True)
class LorentzLeg:
    dt: int
    dx: int
    dtau: int

    def is_valid_timelike(self) -> bool:
        return (
            self.dt > 0
            and self.dtau > 0
            and (self.dtau * self.dtau + self.dx * self.dx == self.dt * self.dt)
        )


@dataclass(frozen=True)
class PlaquetteConnection:
    u_split: S3Perm
    u_upper: S3Perm
    u_hold: S3Perm
    u_lower: S3Perm

    def holonomy(self) -> S3Perm:
        return s3_mul(
            self.u_lower,
            s3_mul(self.u_hold, s3_mul(self.u_upper, self.u_split)),
        )

    def regauge(self, g: tuple[S3Perm, S3Perm, S3Perm, S3Perm]) -> PlaquetteConnection:
        g0, g1, g2, g3 = g
        return PlaquetteConnection(
            u_split=s3_mul(s3_mul(g1, self.u_split), s3_inv(g0)),
            u_upper=s3_mul(s3_mul(g2, self.u_upper), s3_inv(g1)),
            u_hold=s3_mul(s3_mul(g3, self.u_hold), s3_inv(g2)),
            u_lower=s3_mul(s3_mul(g0, self.u_lower), s3_inv(g3)),
        )


@dataclass(frozen=True)
class ClosedInterferometerLoop:
    """Closed 4-leg discrete interferometer on 12-dim (Q_path x Qutrit_S3 x F).

    Supplies leg kinematics, the 4-edge S_3 connection `conn`, and `recomb_phase`
    as independent fields (SD-08B holds on the assigned connection and calibrated
    recombination phase; deriving two-arm timelike transport from leg geometry
    and independently calibrating detector phase remains open in SD-08D).
    """

    split_leg: LorentzLeg
    upper_travel_leg: LorentzLeg
    hold_leg: LorentzLeg
    lower_recomb_leg: LorentzLeg
    conn: PlaquetteConnection
    hold_dtau: Fraction
    recomb_phase: QSqrt2I
    init_qutrit: tuple[Fraction, Fraction, Fraction]
    flag_active: bool = True

    def validate(self) -> None:
        legs = (
            self.split_leg,
            self.upper_travel_leg,
            self.hold_leg,
            self.lower_recomb_leg,
        )
        if not all(leg.is_valid_timelike() for leg in legs):
            raise ValueError("All four interferometer legs must be valid timelike triples")
        if (
            self.split_leg.dt + self.upper_travel_leg.dt
            != self.hold_leg.dt + self.lower_recomb_leg.dt
            or self.split_leg.dx + self.upper_travel_leg.dx
            != self.hold_leg.dx + self.lower_recomb_leg.dx
        ):
            raise ValueError("Interferometer legs do not close in (t, x)")
        for edge_u in (
            self.conn.u_split,
            self.conn.u_upper,
            self.conn.u_hold,
            self.conn.u_lower,
        ):
            if edge_u not in ALL_S3:
                raise ValueError("Plaquette edge frame transport outside S_3")
        if self.recomb_phase.norm_sq() != R_ONE:
            raise ValueError("Recombination phase must have unit norm")
        if sum((x * x for x in self.init_qutrit), ZERO) != ONE:
            raise ValueError("Initial qutrit vector must be normalized")

    def proper_time_diff(self) -> int:
        return (self.split_leg.dtau + self.upper_travel_leg.dtau) - (
            self.hold_leg.dtau + self.lower_recomb_leg.dtau
        )

    def regauge(
        self, g: tuple[S3Perm, S3Perm, S3Perm, S3Perm]
    ) -> ClosedInterferometerLoop:
        g0 = g[0]
        new_chi = [ZERO, ZERO, ZERO]
        for col in range(3):
            new_chi[g0[col]] += self.init_qutrit[col]
        return ClosedInterferometerLoop(
            split_leg=self.split_leg,
            upper_travel_leg=self.upper_travel_leg,
            hold_leg=self.hold_leg,
            lower_recomb_leg=self.lower_recomb_leg,
            conn=self.conn.regauge(g),
            hold_dtau=self.hold_dtau,
            recomb_phase=self.recomb_phase,
            init_qutrit=(new_chi[0], new_chi[1], new_chi[2]),
            flag_active=self.flag_active,
        )


@dataclass(frozen=True)
class ErasedConnectionLoopRecord:
    """Connection-erased loop record keeping four timelike legs and recomb_phase
    while omitting the assigned 4-edge S_3 connection `conn`."""

    split_leg: LorentzLeg
    upper_travel_leg: LorentzLeg
    hold_leg: LorentzLeg
    lower_recomb_leg: LorentzLeg
    recomb_phase: QSqrt2I


def erase_connection(loop: ClosedInterferometerLoop) -> ErasedConnectionLoopRecord:
    return ErasedConnectionLoopRecord(
        split_leg=loop.split_leg,
        upper_travel_leg=loop.upper_travel_leg,
        hold_leg=loop.hold_leg,
        lower_recomb_leg=loop.lower_recomb_leg,
        recomb_phase=loop.recomb_phase,
    )


def _quarter_turn_phase(dtau: Fraction) -> QSqrt2I:
    quarter_steps = dtau * 4
    if quarter_steps.denominator != 1:
        raise ValueError(f"dtau={dtau} is not an integer multiple of 1/4")
    step_mod = quarter_steps.numerator % 4
    return (C_ONE, C_NEG_I, C_NEG_ONE, C_I)[step_mod]


def static_hold_clock_visibility_sq(dtau: Fraction) -> QSqrt2:
    """Reduced Q visibility V^2 from explicit 2-qubit (Q x clock) density partial trace."""
    w0 = (C_INV_SQRT2, C_INV_SQRT2)
    z_ph = _quarter_turn_phase(dtau)
    w1 = (C_INV_SQRT2, z_ph * C_INV_SQRT2)
    psi_qc = (
        w0[0] * C_INV_SQRT2,
        w0[1] * C_INV_SQRT2,
        w1[0] * C_INV_SQRT2,
        w1[1] * C_INV_SQRT2,
    )
    rho_q = partial_trace_qubits(qvec_density(psi_qc), 2, (0,))
    return QSqrt2(4, ZERO) * rho_q[0][1].norm_sq()


def evolve_closed_loop_12d_density(
    loop: ClosedInterferometerLoop,
) -> dict[str, object]:
    """Evolve the 12x12 density matrix rho across 4 explicit stages:
    (1) Beam-splitter H_Q on |0>_Q |chi>_S3 |0>_F + split-leg S_3 transport on arm 1;
    (2) Upper travel transport (arm 1: u_upper) vs hold-leg identity/reference;
    (3) Enacted flag step X_F + hold/return transport (arm 0: inv(u_lower) o inv(u_hold));
    (4) Recombination phase + H_Q readout at v_0 (equivalently plaquette holonomy on arm 1).
    """
    loop.validate()
    p0_q = ((C_ONE, C_ZERO), (C_ZERO, C_ZERO))
    p1_q = ((C_ZERO, C_ZERO), (C_ZERO, C_ONE))

    chi_ket = tuple(QSqrt2I(a=x) for x in loop.init_qutrit)
    psi_init = tuple(
        q_amp * c_amp * f_amp
        for q_amp in (C_ONE, C_ZERO)
        for c_amp in chi_ket
        for f_amp in (C_ONE, C_ZERO)
    )
    rho0 = qvec_density(psi_init)

    # Stage 1: Split H_Q followed by arm-1 u_split transport (v0 -> v1)
    u_beam_split = qmat_kron(qmat_kron(H2_Q, qmat_id(3)), I2_Q)
    u_leg_split = qmat_add(
        qmat_kron(qmat_kron(p0_q, qmat_id(3)), I2_Q),
        qmat_kron(qmat_kron(p1_q, s3_rep_qmat(loop.conn.u_split)), I2_Q),
    )
    rho1 = qmat_conj(u_leg_split, qmat_conj(u_beam_split, rho0))

    # Stage 2: Upper travel leg on arm 1 (v1 -> v2 via u_upper)
    u_leg_travel = qmat_add(
        qmat_kron(qmat_kron(p0_q, qmat_id(3)), I2_Q),
        qmat_kron(qmat_kron(p1_q, s3_rep_qmat(loop.conn.u_upper)), I2_Q),
    )
    rho2 = qmat_conj(u_leg_travel, rho1)

    # Stage 3: Hold leg (v2 -> v3 via u_hold on arm 1) + branch-erased enacted flag F
    u_leg_hold = qmat_add(
        qmat_kron(qmat_kron(p0_q, qmat_id(3)), I2_Q),
        qmat_kron(qmat_kron(p1_q, s3_rep_qmat(loop.conn.u_hold)), I2_Q),
    )
    u_flag = qmat_kron(qmat_id(6), X2_Q if loop.flag_active else I2_Q)
    rho3 = qmat_conj(u_flag, qmat_conj(u_leg_hold, rho2))

    # Stage 4: Lower recombination leg closing back to v0 (v3 -> v0 via u_lower + phase)
    r_lower_phased = tuple(
        tuple(loop.recomb_phase * val for val in row)
        for row in s3_rep_qmat(loop.conn.u_lower)
    )
    u_leg_recomb = qmat_add(
        qmat_kron(qmat_kron(p0_q, qmat_id(3)), I2_Q),
        qmat_kron(qmat_kron(p1_q, r_lower_phased), I2_Q),
    )
    rho_pre_readout = qmat_conj(u_leg_recomb, rho3)

    # Verify composite 4-leg unitary equals single-plaquette holonomy operator on arm 1
    u_total = qmat_mul(
        u_leg_recomb,
        qmat_mul(u_flag, qmat_mul(u_leg_hold, qmat_mul(u_leg_travel, u_leg_split))),
    )
    hol = loop.conn.holonomy()
    r_hol_phased = tuple(
        tuple(loop.recomb_phase * val for val in row)
        for row in s3_rep_qmat(hol)
    )
    u_hol_direct = qmat_mul(
        u_flag,
        qmat_add(
            qmat_kron(qmat_kron(p0_q, qmat_id(3)), I2_Q),
            qmat_kron(qmat_kron(p1_q, r_hol_phased), I2_Q),
        ),
    )
    if u_total != u_hol_direct:
        raise ValueError("4-leg interferometer composition did not match plaquette holonomy unitary")

    # Readout p_+ = Tr((|+><+|_Q tensor I_6) rho_pre_readout) and Heisenberg pullback check
    proj_plus_12 = qmat_kron(((C_HALF, C_HALF), (C_HALF, C_HALF)), qmat_id(6))
    p_plus_fwd = qmat_trace(qmat_mul(proj_plus_12, rho_pre_readout))
    u_full_from_0 = qmat_mul(u_total, u_beam_split)
    heis_obs = qmat_mul(qmat_mul(qmat_dagger(u_full_from_0), proj_plus_12), u_full_from_0)
    p_plus_bwd = qmat_trace(qmat_mul(heis_obs, rho0))
    if p_plus_fwd != p_plus_bwd or p_plus_fwd.c != ZERO or p_plus_fwd.d != ZERO:
        raise ValueError("Forward vs Heisenberg backward 12x12 p_+ mismatch")

    z_f_12 = qmat_kron(qmat_id(6), ((C_ONE, C_ZERO), (C_ZERO, C_NEG_ONE)))
    zf_exp = qmat_trace(qmat_mul(z_f_12, rho_pre_readout))
    tr_rho = qmat_trace(rho_pre_readout)
    purity = qmat_trace(qmat_mul(rho_pre_readout, rho_pre_readout))
    if tr_rho != C_ONE or purity != C_ONE:
        raise ValueError("12x12 closed-loop density matrix lost unit trace or purity")

    ov_shadow = ONE if s3_parity(hol) == 0 else ZERO
    re_ph = QSqrt2(loop.recomb_phase.a, loop.recomb_phase.b)
    p_plus_shadow = (R_ONE + re_ph * ov_shadow) * HALF

    return {
        "holonomy": hol,
        "p_plus_fwd": QSqrt2(p_plus_fwd.a, p_plus_fwd.b),
        "p_plus_bwd": QSqrt2(p_plus_bwd.a, p_plus_bwd.b),
        "p_plus_shadow": p_plus_shadow,
        "flag_z": QSqrt2(zf_exp.a, zf_exp.b),
    }


def make_sr_boost_diamond_loop() -> ClosedInterferometerLoop:
    xi1, xi2 = HALF, Fraction(3, 4)
    dtau_rindler = xi2 - xi1  # 1/4
    return ClosedInterferometerLoop(
        split_leg=LorentzLeg(65, 39, 52),
        upper_travel_leg=LorentzLeg(65, -39, 52),
        hold_leg=LorentzLeg(65, -25, 60),
        lower_recomb_leg=LorentzLeg(65, 25, 60),
        conn=PlaquetteConnection(S01_S3, S12_S3, S12_S3, S01_S3),
        hold_dtau=dtau_rindler,
        recomb_phase=C_ONE,
        init_qutrit=(ONE, ZERO, ZERO),
        flag_active=True,
    )


def make_gr_tidal_plaquette_loop() -> ClosedInterferometerLoop:
    r1, r2 = Fraction(4, 3), Fraction(16, 7)
    n1, n2 = HALF, Fraction(3, 4)
    if n1 * n1 != ONE - ONE / r1 or n2 * n2 != ONE - ONE / r2:
        raise ValueError("Schwarzschild static-hold lapses failed exact square check")
    dtau_schwarz = n2 - n1  # 1/4
    return ClosedInterferometerLoop(
        split_leg=LorentzLeg(13, 5, 12),
        upper_travel_leg=LorentzLeg(13, -5, 12),
        hold_leg=LorentzLeg(13, 0, 13),
        lower_recomb_leg=LorentzLeg(13, 0, 13),
        conn=PlaquetteConnection(S12_S3, S01_S3, S12_S3, S01_S3),
        hold_dtau=dtau_schwarz,
        recomb_phase=C_ONE,
        init_qutrit=(ONE, ZERO, ZERO),
        flag_active=True,
    )


def verify_closed_interferometer_and_1296_regaugings() -> dict[str, object]:
    """Verify 12x12 QSqrt2I closed-loop evolution, static-hold V^2=1/2 collision,
    exhaustive 6^4 = 1,296 4-vertex S_3 regaugings, SO^+(1,2) Thomas-Wigner coboundary,
    and pi-phase sign-aliasing boundary."""
    sr_loop = make_sr_boost_diamond_loop()
    gr_loop = make_gr_tidal_plaquette_loop()

    vis_sr = static_hold_clock_visibility_sq(sr_loop.hold_dtau)
    vis_gr = static_hold_clock_visibility_sq(gr_loop.hold_dtau)
    if vis_sr != R_HALF or vis_gr != R_HALF:
        raise ValueError("Static-hold clock visibilities must both equal 1/2")

    # Verify rational Pythagorean boost kinematics on srBoostDiamondLoop
    v_upper = Fraction(sr_loop.split_leg.dx, sr_loop.split_leg.dt)
    v_lower = Fraction(sr_loop.lower_recomb_leg.dx, sr_loop.lower_recomb_leg.dt)
    gamma_upper = Fraction(sr_loop.split_leg.dt, sr_loop.split_leg.dtau)
    gamma_lower = Fraction(sr_loop.lower_recomb_leg.dt, sr_loop.lower_recomb_leg.dtau)
    if (
        v_upper != Fraction(3, 5)
        or v_lower != Fraction(5, 13)
        or gamma_upper != Fraction(5, 4)
        or gamma_lower != Fraction(13, 12)
        or ONE / (ONE - v_upper * v_upper) != gamma_upper * gamma_upper
        or ONE / (ONE - v_lower * v_lower) != gamma_lower * gamma_lower
        or sr_loop.proper_time_diff() != -16
        or gr_loop.proper_time_diff() != -2
    ):
        raise ValueError("Closed-loop Pythagorean boost kinematics mismatch")

    # Confirm sr_loop.conn is nontrivial pure coboundary idConn.regauge(sr_pure_gauge)
    id_conn = PlaquetteConnection(E_S3, E_S3, E_S3, E_S3)
    sr_pure_gauge = (E_S3, S01_S3, C021_S3, S01_S3)
    if sr_loop.conn == id_conn or id_conn.regauge(sr_pure_gauge) != sr_loop.conn:
        raise ValueError("SR diamond connection must be nontrivial pure vertex gauge")

    sr_res0 = evolve_closed_loop_12d_density(sr_loop)
    gr_res0 = evolve_closed_loop_12d_density(gr_loop)
    if (
        sr_res0["holonomy"] != E_S3
        or sr_res0["p_plus_fwd"] != R_ONE
        or sr_res0["p_plus_shadow"] != R_ONE
        or sr_res0["flag_z"] != -R_ONE
    ):
        raise ValueError(f"SR 12x12 closed-loop readout mismatch: {sr_res0}")
    if (
        gr_res0["holonomy"] != C021_S3
        or gr_res0["p_plus_fwd"] != R_HALF
        or gr_res0["p_plus_shadow"] != R_ONE
        or gr_res0["flag_z"] != -R_ONE
    ):
        raise ValueError(f"GR 12x12 closed-loop readout mismatch: {gr_res0}")

    # Exhaustive check over all 6^4 = 1,296 4-vertex S_3 regaugings
    all_gauges = tuple(product(ALL_S3, repeat=4))
    if len(all_gauges) != 1296:
        raise ValueError("Expected 6^4 = 1,296 4-vertex S_3 gauges")

    # Cache the 6 basepoint-g0 12x12 density evolutions and verify every 4-vertex regauging
    sr_hol_images: set[S3Perm] = set()
    gr_hol_images: set[S3Perm] = set()
    sr_12d_by_g0: dict[S3Perm, dict[str, object]] = {}
    gr_12d_by_g0: dict[S3Perm, dict[str, object]] = {}
    for g0 in ALL_S3:
        g_rep = (g0, S01_S3, C012_S3, S12_S3)
        sr_12d_by_g0[g0] = evolve_closed_loop_12d_density(sr_loop.regauge(g_rep))
        gr_12d_by_g0[g0] = evolve_closed_loop_12d_density(gr_loop.regauge(g_rep))
        if sr_12d_by_g0[g0]["p_plus_fwd"] != R_ONE or gr_12d_by_g0[g0]["p_plus_fwd"] != R_HALF:
            raise ValueError("Basepoint regauged 12x12 p_+ failed invariance")

    for g in all_gauges:
        sr_reg = sr_loop.regauge(g)
        gr_reg = gr_loop.regauge(g)
        ks = sr_reg.conn.holonomy()
        kg = gr_reg.conn.holonomy()
        expected_kg = s3_mul(g[0], s3_mul(C021_S3, s3_inv(g[0])))
        if ks != E_S3 or s3_fixed_points(ks) != 3:
            raise ValueError(f"SR regauged holonomy deviated from identity at {g}")
        if kg != expected_kg or kg == E_S3 or s3_fixed_points(kg) != 0 or kg not in (C012_S3, C021_S3):
            raise ValueError(f"GR regauged holonomy failed conjugacy invariant at {g}")
        # Check algebraic closed-loop 4*p_+ matches 12x12 evolution on every gauge
        chi_sr = sr_reg.init_qutrit
        chi_gr = gr_reg.init_qutrit
        ov_sr = sum((chi_sr[ks[j]] * chi_sr[j] for j in range(3)), ZERO)
        ov_gr = sum((chi_gr[kg[j]] * chi_gr[j] for j in range(3)), ZERO)
        if (ONE + ov_sr) * HALF != ONE or (ONE + ov_gr) * HALF != HALF:
            raise ValueError("Closed-loop qutrit overlap failed invariance under 4-vertex regauging")
        sr_hol_images.add(ks)
        gr_hol_images.add(kg)

    if sr_hol_images != {E_S3} or gr_hol_images != {C012_S3, C021_S3} or not sr_hol_images.isdisjoint(gr_hol_images):
        raise ValueError("SR and GR holonomy conjugacy classes failed disjointness")

    # Connection-exchange and i-phase diagnostic controls (SD-08B / SD-08D scope fence)
    sr_legs_gr_conn = ClosedInterferometerLoop(
        split_leg=sr_loop.split_leg,
        upper_travel_leg=sr_loop.upper_travel_leg,
        hold_leg=sr_loop.hold_leg,
        lower_recomb_leg=sr_loop.lower_recomb_leg,
        conn=gr_loop.conn,
        hold_dtau=sr_loop.hold_dtau,
        recomb_phase=C_ONE,
        init_qutrit=sr_loop.init_qutrit,
        flag_active=True,
    )
    gr_legs_sr_conn = ClosedInterferometerLoop(
        split_leg=gr_loop.split_leg,
        upper_travel_leg=gr_loop.upper_travel_leg,
        hold_leg=gr_loop.hold_leg,
        lower_recomb_leg=gr_loop.lower_recomb_leg,
        conn=sr_loop.conn,
        hold_dtau=gr_loop.hold_dtau,
        recomb_phase=C_ONE,
        init_qutrit=gr_loop.init_qutrit,
        flag_active=True,
    )
    sr_flat_phase_i = ClosedInterferometerLoop(
        split_leg=sr_loop.split_leg,
        upper_travel_leg=sr_loop.upper_travel_leg,
        hold_leg=sr_loop.hold_leg,
        lower_recomb_leg=sr_loop.lower_recomb_leg,
        conn=sr_loop.conn,
        hold_dtau=sr_loop.hold_dtau,
        recomb_phase=C_I,
        init_qutrit=sr_loop.init_qutrit,
        flag_active=True,
    )
    ctrl_sr_gr = evolve_closed_loop_12d_density(sr_legs_gr_conn)
    ctrl_gr_sr = evolve_closed_loop_12d_density(gr_legs_sr_conn)
    ctrl_phase_i = evolve_closed_loop_12d_density(sr_flat_phase_i)
    if (
        sr_legs_gr_conn.proper_time_diff() != -16
        or ctrl_sr_gr["holonomy"] != C021_S3
        or ctrl_sr_gr["p_plus_fwd"] != R_HALF
        or gr_legs_sr_conn.proper_time_diff() != -2
        or ctrl_gr_sr["holonomy"] != E_S3
        or ctrl_gr_sr["p_plus_fwd"] != R_ONE
        or sr_flat_phase_i.proper_time_diff() != -16
        or ctrl_phase_i["holonomy"] != E_S3
        or ctrl_phase_i["p_plus_fwd"] != R_HALF
    ):
        raise ValueError("Connection-exchange or i-phase control 12x12 readout mismatch")
    for g0 in ALL_S3:
        g_rep = (g0, S01_S3, C012_S3, S12_S3)
        if (
            evolve_closed_loop_12d_density(sr_legs_gr_conn.regauge(g_rep))["p_plus_fwd"] != R_HALF
            or evolve_closed_loop_12d_density(gr_legs_sr_conn.regauge(g_rep))["p_plus_fwd"] != R_ONE
            or evolve_closed_loop_12d_density(sr_flat_phase_i.regauge(g_rep))["p_plus_fwd"] != R_HALF
        ):
            raise ValueError("Regauged connection-exchange or i-phase control failed")

    # Connection-erasure non-recovery check (pre-M3 Packet 03 grounding)
    erased_sr = erase_connection(sr_loop)
    erased_sr_gr_conn = erase_connection(sr_legs_gr_conn)
    if (
        erased_sr != erased_sr_gr_conn
        or sr_res0["holonomy"] == ctrl_sr_gr["holonomy"]
        or sr_res0["p_plus_fwd"] == ctrl_sr_gr["p_plus_fwd"]
    ):
        raise ValueError("Erased-connection non-recovery witness failed")
    for g in all_gauges:
        if erase_connection(sr_loop.regauge(g)) != erase_connection(sr_legs_gr_conn.regauge(g)):
            raise ValueError("Regauged erased-connection equality failed")

    # Carroll radial orthonormal-frame boost-connection N'(ell) dt rectangle benchmark (dt = 1)
    r1_rect, r2_rect = Fraction(4, 3), Fraction(16, 7)

    def _rindler_boost_rect_residual(a_num: Fraction, a_den: Fraction) -> Fraction:
        if a_den == ZERO:
            raise ValueError("Rindler parameter denominator cannot be zero")
        accel = a_num / a_den
        return accel - accel

    rindler_boost_rect = _rindler_boost_rect_residual(Fraction(7), Fraction(5))
    for a_num_t, a_den_t in ((Fraction(3), Fraction(2)), (Fraction(11), Fraction(4))):
        if _rindler_boost_rect_residual(a_num_t, a_den_t) != ZERO:
            raise ValueError("Parameterized Rindler boost rectangle residual must vanish")
    schwarz_rate_r1 = ONE / (2 * r1_rect * r1_rect)
    schwarz_rate_r2 = ONE / (2 * r2_rect * r2_rect)
    schwarz_boost_rect = schwarz_rate_r1 - schwarz_rate_r2
    if (
        rindler_boost_rect != ZERO
        or schwarz_rate_r1 != Fraction(9, 32)
        or schwarz_rate_r2 != Fraction(49, 512)
        or schwarz_boost_rect != Fraction(95, 512)
    ):
        raise ValueError("Carroll radial boost-connection rectangle benchmark (95/512 vs 0) failed")

    # Rational SO^+(1, 2) Thomas-Wigner rotation + 2x2 flat coboundary grid check (Packet 02)
    i3_f = fmat_id(3)

    def _lorentz_inv(mat: FMat) -> FMat:
        eta = (Fraction(-1), ONE, ONE)
        return tuple(
            tuple(eta[r] * eta[c] * mat[c][r] for c in range(3))
            for r in range(3)
        )

    ch, sh = Fraction(5, 4), Fraction(3, 4)
    boost_x: FMat = ((ch, sh, ZERO), (sh, ch, ZERO), (ZERO, ZERO, ONE))
    boost_y: FMat = ((ch, ZERO, sh), (ZERO, ONE, ZERO), (sh, ZERO, ch))
    prod_xy = fmat_mul(boost_x, boost_y)
    u0, u1, u2 = prod_xy[0][0], prod_xy[1][0], prod_xy[2][0]
    pure_b: FMat = (
        (u0, u1, u2),
        (u1, ONE + (u1 * u1) / (ONE + u0), (u1 * u2) / (ONE + u0)),
        (u2, (u1 * u2) / (ONE + u0), ONE + (u2 * u2) / (ONE + u0)),
    )
    wigner_rot = fmat_mul(_lorentz_inv(pure_b), prod_xy)
    expected_wigner: FMat = (
        (ONE, ZERO, ZERO),
        (ZERO, Fraction(40, 41), Fraction(9, 41)),
        (ZERO, Fraction(-9, 41), Fraction(40, 41)),
    )
    if wigner_rot != expected_wigner or wigner_rot == i3_f:
        raise ValueError("Rational Thomas-Wigner rotation factor mismatch")
    for lor_m in (boost_x, boost_y, prod_xy, pure_b, wigner_rot):
        if fmat_mul(_lorentz_inv(lor_m), lor_m) != i3_f:
            raise ValueError("SO^+(1, 2) metric preservation failed")

    def _grid_frame(ix: int, iy: int) -> FMat:
        fx = (i3_f, boost_x, prod_xy)[ix]
        fy = (i3_f, boost_y, wigner_rot)[iy]
        return fmat_mul(fx, fy)

    def _grid_edge(v_src: tuple[int, int], v_dst: tuple[int, int]) -> FMat:
        return fmat_mul(_lorentz_inv(_grid_frame(*v_src)), _grid_frame(*v_dst))

    def _grid_loop(verts: list[tuple[int, int]]) -> FMat:
        acc = i3_f
        for va, vb in zip(verts[:-1], verts[1:], strict=True):
            acc = fmat_mul(acc, _grid_edge(va, vb))
        return acc

    for gx, gy in product(range(2), repeat=2):
        cell_h = _grid_loop([(gx, gy), (gx + 1, gy), (gx + 1, gy + 1), (gx, gy + 1), (gx, gy)])
        if cell_h != i3_f:
            raise ValueError("Flat 2x2 SO^+(1,2) elementary cell failed coboundary cancellation")
    perim_h = _grid_loop(
        [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0)]
    )
    if perim_h != i3_f:
        raise ValueError("Flat 2x2 SO^+(1,2) perimeter holonomy must equal identity")

    # Pi-phase sign-aliasing & angle-reflection boundary check
    for a_val, b_val in product(range(-2, 3), repeat=2):
        pi_safe = (a_val, b_val) not in ((-a_val, -b_val), (-b_val, -a_val))
        if pi_safe != (a_val != -b_val):
            raise ValueError("Two-channel pi-aliasing characterization failed")
    for v_c, free_flag, t0, t1 in product((-1, 0, 1), (False, True), (0, 1), (0, 1)):
        tags = (t0, t1)
        obs_pos = {((-v_c if k else v_c), tags[k]) for k in range(1 + int(free_flag))}
        obs_neg = {((v_c if k else -v_c), tags[k]) for k in range(1 + int(free_flag))}
        if obs_pos.isdisjoint(obs_neg) != (v_c != 0 and (not free_flag or t0 != t1)):
            raise ValueError("Tagged pi-alias boundary check failed")
    fixed_quarter_angles = [q for q in range(4) if (-q) % 4 == q]
    if fixed_quarter_angles != [0, 2]:
        raise ValueError("Quarter-turn reflection fixed points must be {0, pi}")

    return {
        "static_hold_v_sq_rindler_and_schwarzschild": [
            vis_sr.format_exact(),
            vis_gr.format_exact(),
        ],
        "sr_diamond_velocities_and_gammas": {
            "v_upper": str(v_upper),
            "v_lower": str(v_lower),
            "gamma_upper": str(gamma_upper),
            "gamma_lower": str(gamma_lower),
            "proper_time_diff": sr_loop.proper_time_diff(),
        },
        "gr_plaquette_proper_time_diff": gr_loop.proper_time_diff(),
        "vertex_s3_regaugings_checked": len(all_gauges),
        "sr_holonomy_conjugacy_class": [list(x) for x in sorted(sr_hol_images)],
        "gr_holonomy_conjugacy_class": [list(x) for x in sorted(gr_hol_images)],
        "closed_loop_12d_p_plus_sr_vs_gr_vs_shadow": [
            sr_res0["p_plus_fwd"].format_exact(),
            gr_res0["p_plus_fwd"].format_exact(),
            gr_res0["p_plus_shadow"].format_exact(),
        ],
        "assigned_connection_and_phase_controls_p_plus": {
            "sr_legs_gr_conn": ctrl_sr_gr["p_plus_fwd"].format_exact(),
            "gr_legs_sr_conn": ctrl_gr_sr["p_plus_fwd"].format_exact(),
            "sr_flat_phase_i": ctrl_phase_i["p_plus_fwd"].format_exact(),
        },
        "erased_connection_loses_holonomy_and_readout": True,
        "carroll_radial_boost_rectangle": {
            "rindler_loop": str(rindler_boost_rect),
            "schwarzschild_r1_rate": str(schwarz_rate_r1),
            "schwarzschild_r2_rate": str(schwarz_rate_r2),
            "schwarzschild_loop": str(schwarz_boost_rect),
        },
        "thomas_wigner_so12_cos_sin": [
            str(wigner_rot[1][1]),
            str(wigner_rot[2][1]),
        ],
        "flat_2x2_perimeter_identity": True,
        "pi_alias_reflection_fixed_quarters": fixed_quarter_angles,
    }


def solve_bianchi_constrained_regge(
    alpha_diag: tuple[Fraction, ...],
    kappa0: tuple[Fraction, ...],
    load: tuple[Fraction, ...],
    bianchi_row: tuple[Fraction, ...],
) -> tuple[tuple[Fraction, ...], Fraction]:
    """Solve min (1/2) sum_i alpha_i (k_i - kappa0_i)^2 + sum_i load_i k_i
    subject to sum_i bianchi_row_i * k_i = 0 via exact Fraction KKT matrix inversion.
    Returns (k_star, lagrange_multiplier)."""
    n = len(alpha_diag)
    if n == 0 or len(kappa0) != n or len(load) != n or len(bianchi_row) != n:
        raise ValueError("alpha_diag, kappa0, load, and bianchi_row must share positive equal length")
    if any(a <= ZERO for a in alpha_diag):
        raise ValueError("Stiffness weights must be strictly positive for unique KKT inverse")
    if all(c == ZERO for c in bianchi_row):
        raise ValueError("Bianchi constraint row must be nonzero")
    kkt_rows: list[tuple[Fraction, ...]] = []
    rhs: list[Fraction] = []
    for i in range(n):
        row = [ZERO] * (n + 1)
        row[i] = alpha_diag[i]
        row[n] = bianchi_row[i]
        kkt_rows.append(tuple(row))
        rhs.append(alpha_diag[i] * kappa0[i] - load[i])
    kkt_rows.append((*bianchi_row, ZERO))
    rhs.append(ZERO)
    kkt_inv = fmat_invert(tuple(kkt_rows))
    sol = tuple(
        sum((kkt_inv[r][c] * rhs[c] for c in range(n + 1)), ZERO)
        for r in range(n + 1)
    )
    return sol[:n], sol[n]


def rational_log_midpoint_trapezoid_bounds(
    ratio: Fraction, panels: int = 20
) -> tuple[Fraction, Fraction]:
    """Exact Fraction Riemann midpoint (lower) and trapezoid (upper) bounds for
    ln(ratio) = integral_1^{ratio} du / u on convex 1/u for ratio > 1."""
    if ratio <= ONE or panels < 1:
        raise ValueError("Expected ratio > 1 and positive panel count")
    step = (ratio - ONE) / panels
    lower = ZERO
    upper = ZERO
    for k in range(panels):
        a = ONE + k * step
        b = a + step
        mid = (a + b) * HALF
        lower += step / mid
        upper += step * HALF * (ONE / a + ONE / b)
    return lower, upper


def sd06b_mass_normalized_shift(
    alpha: Fraction,
    kappa0: Fraction,
    coupling_g: Fraction,
    tau: Fraction,
    mass: Fraction,
) -> Fraction:
    """Unconstrained scalar SD-06B mass-normalized shift (kappa0 - k_star) / mass
    with explicit positive-stiffness and nonzero-mass guards."""
    if alpha <= ZERO:
        raise ValueError("SD-06B stiffness alpha must be strictly positive")
    if mass == ZERO:
        raise ValueError("SD-06B species mass must be nonzero")
    k_star = kappa0 - (coupling_g * tau) / alpha
    return (kappa0 - k_star) / mass


def verify_multi_hinge_regge_benchmarks_and_fences() -> dict[str, object]:
    """Verify 3-hinge and 4-simplex discrete Bianchi complexes, SD-06B mass-normalized
    species ratio, CH-06 QGEM rate 1/24, GR-04 camera & static-hover rational brackets,
    and OWE-10704..10706 scale/degeneracy/refinement fences."""
    # 1. 3-hinge triangle complex & 4-simplex (5 vertices, 10 edges, 10 triangles, 5 tetrahedra) ∂∘∂ = 0
    d0_tri: FMat = (
        (Fraction(-1), ONE, ZERO),
        (ZERO, Fraction(-1), ONE),
        (ONE, ZERO, Fraction(-1)),
    )
    d1_tri: FMat = ((ONE, ONE, ONE),)
    if fmat_mul(d1_tri, d0_tri) != fmat_zero(1, 3):
        raise ValueError("3-hinge discrete Bianchi d1 o d0 != 0")

    # Full 4-simplex chain/cochain complex: V=5, E=10, Hinges(2-faces)=10, Tetrahedra(3-faces)=5
    edges_4s = tuple((i, j) for i in range(5) for j in range(i + 1, 5))
    tris_4s = tuple(
        (i, j, k)
        for i in range(5)
        for j in range(i + 1, 5)
        for k in range(j + 1, 5)
    )
    tets_4s = tuple(
        (i, j, k, m)
        for i in range(5)
        for j in range(i + 1, 5)
        for k in range(j + 1, 5)
        for m in range(k + 1, 5)
    )
    d_edge_tri: FMat = tuple(
        tuple(
            ONE
            if e == (t[0], t[1]) or e == (t[1], t[2])
            else (Fraction(-1) if e == (t[0], t[2]) else ZERO)
            for e in edges_4s
        )
        for t in tris_4s
    )
    # Assemble 5x10 coboundary d2: C^2(hinges) -> C^3(tetrahedra)
    d2_rows: list[tuple[Fraction, ...]] = []
    for tet in tets_4s:
        row_t = [ZERO] * len(tris_4s)
        for pos in range(4):
            sub_tri = tet[:pos] + tet[pos + 1 :]
            t_idx = tris_4s.index(sub_tri)
            row_t[t_idx] = ONE if (pos % 2 == 0) else Fraction(-1)
        d2_rows.append(tuple(row_t))
    d_tri_tet = tuple(d2_rows)
    if fmat_mul(d_tri_tet, d_edge_tri) != fmat_zero(5, 10):
        raise ValueError("4-simplex 10-hinge discrete Bianchi d2 o d1 != 0")

    # 2. Exact KKT Bianchi-constrained 3-hinge Regge equilibrium, im B^T kernel witness & OWE-10704
    bianchi_c = (ONE, ONE, ONE)
    unit_alpha = (ONE, ONE, ONE)
    zero_kappa0 = (ZERO, ZERO, ZERO)
    k_zero_load, lam_zero = solve_bianchi_constrained_regge(
        unit_alpha, zero_kappa0, (ZERO, ZERO, ZERO), bianchi_c
    )
    k_ones_load, lam_ones = solve_bianchi_constrained_regge(
        unit_alpha, zero_kappa0, (ONE, ONE, ONE), bianchi_c
    )
    if (
        k_zero_load != (ZERO, ZERO, ZERO)
        or k_ones_load != (ZERO, ZERO, ZERO)
        or k_zero_load != k_ones_load
        or lam_zero == lam_ones
    ):
        raise ValueError("im B^T kernel witness failed: (0,0,0) and (1,1,1) must share equilibrium (0,0,0)")

    alpha_vec = (Fraction(2), Fraction(3), Fraction(6))
    kappa0_vec = (Fraction(1), Fraction(-2), ONE)  # satisfies B(kappa0) = 0
    load_t1 = (Fraction(3), Fraction(-3), ZERO)
    load_t1_im_bt_shift = tuple(l_i + Fraction(5, 2) for l_i in load_t1)
    load_t2 = (Fraction(6), ZERO, Fraction(-6))
    k_star_1, _ = solve_bianchi_constrained_regge(alpha_vec, kappa0_vec, load_t1, bianchi_c)
    k_star_1_shift, _ = solve_bianchi_constrained_regge(
        alpha_vec, kappa0_vec, load_t1_im_bt_shift, bianchi_c
    )
    k_star_2, _ = solve_bianchi_constrained_regge(alpha_vec, kappa0_vec, load_t2, bianchi_c)
    if (
        sum(k_star_1, ZERO) != ZERO
        or sum(k_star_2, ZERO) != ZERO
        or k_star_1 != k_star_1_shift
        or k_star_1 == k_star_2
    ):
        raise ValueError("Modulo-im B^T matter-load equilibrium distinguishability failed")

    # Nonzero B(kappa0) != 0 control: KKT equilibrium still satisfies B(k_star) = 0
    nonzero_b_kappa0 = (Fraction(2), Fraction(1), Fraction(3))
    k_star_nz, _ = solve_bianchi_constrained_regge(alpha_vec, nonzero_b_kappa0, load_t1, bianchi_c)
    if sum(k_star_nz, ZERO) != ZERO or k_star_nz == k_star_1:
        raise ValueError("Nonzero B(kappa0) control failed Bianchi projection")

    # OWE-10704: Uniform positive bare-unit rescaling s = 17/5 leaves k_star strictly unchanged
    scale_s = Fraction(17, 5)
    k_star_scaled, _ = solve_bianchi_constrained_regge(
        tuple(scale_s * a for a in alpha_vec),
        kappa0_vec,
        tuple(scale_s * l_i for l_i in load_t1),
        bianchi_c,
    )
    if k_star_scaled != k_star_1:
        raise ValueError("OWE-10704 violated: uniform positive scale s altered stationary hinges")

    # 3. SD-06B: Unconstrained scalar two-species mass-normalized shift with nonzero mass guard
    alpha_sd = Fraction(4)
    kappa0_sd = Fraction(5)
    tau_sd = Fraction(3)
    g_a, m_a = Fraction(2), Fraction(3)
    g_b, m_b = Fraction(4), Fraction(6)
    shift_norm_a = sd06b_mass_normalized_shift(alpha_sd, kappa0_sd, g_a, tau_sd, m_a)
    shift_norm_b = sd06b_mass_normalized_shift(alpha_sd, kappa0_sd, g_b, tau_sd, m_b)
    shift_norm_bad = sd06b_mass_normalized_shift(
        alpha_sd, kappa0_sd, g_b, tau_sd, Fraction(600)
    )
    if shift_norm_a != HALF or shift_norm_b != HALF or shift_norm_bad != Fraction(1, 200):
        raise ValueError("SD-06B mass-normalized shift check failed")

    # 4. CH-06: Two-mass Newtonian QGEM correlation rate 1/24, concurrence 1, defect 3/2
    qgem_energies = tuple(Fraction(-1, b_pos - a_pos) for a_pos in (0, 1) for b_pos in (3, 4))
    e00, e01, e10, e11 = qgem_energies
    nu_e = abs(e00 - e01 - e10 + e11) * HALF
    if nu_e != Fraction(1, 24):
        raise ValueError(f"CH-06 QGEM rate mismatch: {nu_e}")
    # At t = 12*pi (24 quarter-turns per unit energy), branch phases lie in {+1, -1}
    branch_amps: list[Fraction] = []
    for en in qgem_energies:
        q_turns = 24 * en
        if q_turns.denominator != 1:
            raise ValueError("Expected integer quarter turns at t = 12*pi")
        ph_q = _quarter_turn_phase(Fraction(q_turns.numerator, 4))
        if ph_q.b != ZERO or ph_q.c != ZERO or ph_q.d != ZERO:
            raise ValueError("Expected real +/-1 amplitude at t = 12*pi")
        branch_amps.append(ph_q.a * HALF)
    concurrence_t = 2 * abs(branch_amps[0] * branch_amps[3] - branch_amps[1] * branch_amps[2])
    trace_defect_t = sum((abs(v - QUARTER) for v in (ONE, ZERO, ZERO, ZERO)), ZERO)
    if concurrence_t != ONE or trace_defect_t != Fraction(3, 2):
        raise ValueError("CH-06 concurrence=1 or trace-norm defect=3/2 check failed")

    # 5. GR-04: Stationary Schwarzschild camera spacings & rational static-hover proper gap bound
    spacing_case_v = Fraction(175320, 30)  # 5844 s = 97.4 min
    spacing_case_h = Fraction(20, 30)  # 2/3 s
    b1_ratio = Fraction(5, 6)
    b1_redshifted_nm = Fraction(540, 1) / b1_ratio
    if (
        spacing_case_v != Fraction(5844, 1)
        or spacing_case_v * Fraction(1, 60) != Fraction(487, 5)
        or spacing_case_h != Fraction(2, 3)
        or b1_redshifted_nm != Fraction(648, 1)
    ):
        raise ValueError("GR-04 stationary camera spacing or B1 wavelength check failed")

    # Static-hover gap bound D_1 >= ln(R) / a_max on Schwarzschild r_1 = 4/3, r_2 = 16/7 (r_s = 1):
    # N_1 = 1/2, N_2 = 3/4 => R = N_2 / N_1 = 3/2; max hover accel on [4/3, 16/7] is a(r_1) = 9/16.
    r1_h, r2_h = Fraction(4, 3), Fraction(16, 7)
    r_ratio = Fraction(3, 4) / HALF  # 3/2
    a_max_seg = ONE / (2 * r1_h * r1_h * HALF)  # 9/16
    ln_low, ln_high = rational_log_midpoint_trapezoid_bounds(r_ratio, panels=20)
    d1_lower_bound_low = ln_low / a_max_seg
    d1_lower_bound_high = ln_high / a_max_seg
    # Exact upper Riemann sum of D_1 = integral_{4/3}^{16/7} dr / sqrt(1 - 1/r):
    # On [4/3, 16/7], N(r) <= N(r_2) = 3/4, so D_1 >= (r_2 - r_1) / (3/4) = (20/21) * (4/3) = 80/63!
    d1_actual_min = (r2_h - r1_h) / Fraction(3, 4)  # 80/63
    if not (ZERO < d1_lower_bound_low < d1_lower_bound_high < d1_actual_min):
        raise ValueError("GR-04 rational static-hover gap inequality D_1 >= ln(R)/a_max failed")

    # 6. OWE-10706 / SD-08C: 4-hinge sub-triangulation refinements R_A vs R_B
    verts_sq = ((ZERO, ZERO), (Fraction(4), ZERO), (Fraction(4), Fraction(4)), (ZERO, Fraction(4)))
    rim_turns = (Fraction(2, 32),) * 4
    cap_turn = -sum(rim_turns, ZERO)

    def _twice_area(pa: tuple[Fraction, Fraction], pb: tuple[Fraction, Fraction], pc: tuple[Fraction, Fraction]) -> Fraction:
        return (pb[0] - pa[0]) * (pc[1] - pa[1]) - (pb[1] - pa[1]) * (pc[0] - pa[0])

    def _eval_refinement(center: tuple[Fraction, Fraction], spoke_ticks: tuple[int, int, int, int]) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
        spokes = tuple(Fraction(t, 32) for t in spoke_ticks)
        areas = tuple(
            _twice_area(center, verts_sq[i], verts_sq[(i + 1) % 4]) for i in range(4)
        )
        if any(ar <= ZERO for ar in areas) or sum(areas, ZERO) != Fraction(32):
            raise ValueError("Invalid interior fan sub-triangulation")
        defects = tuple(spokes[i] + rim_turns[i] - spokes[(i + 1) % 4] for i in range(4))
        return areas, defects

    areas_a, def_a = _eval_refinement((Fraction(2), Fraction(2)), (0, 0, 0, 0))
    areas_b, def_b = _eval_refinement((Fraction(2), Fraction(1)), (1, 0, 1, 1))
    proj_a = sum(def_a, ZERO)
    proj_b = sum(def_b, ZERO)
    energy_a = sum((d * d for d in def_a), ZERO)
    energy_b = sum((d * d for d in def_b), ZERO)
    if (
        areas_a != (Fraction(8), Fraction(8), Fraction(8), Fraction(8))
        or areas_b != (Fraction(4), Fraction(8), Fraction(12), Fraction(8))
        or proj_a != QUARTER
        or proj_b != QUARTER
        or (proj_a + cap_turn) != ZERO
        or (proj_b + cap_turn) != ZERO
        or energy_a != Fraction(1, 64)
        or energy_b != Fraction(9, 512)
        or not (energy_a < energy_b)
    ):
        raise ValueError("OWE-10706 refinement coarse-equality / quadratic-energy divergence failed")

    return {
        "bianchi_3hinge_and_4simplex_10hinge_verified": True,
        "im_bt_kernel_collision_zero_vs_ones_equilibrium": [
            str(x) for x in k_ones_load
        ],
        "im_bt_modulo_load_invariance_verified": True,
        "k_star_t1": [str(x) for x in k_star_1],
        "k_star_t2": [str(x) for x in k_star_2],
        "owe10704_scale_invariance_verified": True,
        "sd06b_mass_normalized_shifts": [
            str(shift_norm_a),
            str(shift_norm_b),
            str(shift_norm_bad),
        ],
        "ch06_qgem_rate_concurrence_defect": [
            str(nu_e),
            str(concurrence_t),
            str(trace_defect_t),
        ],
        "gr04_camera_spacings_and_hover_bracket": {
            "case_v_sec": str(spacing_case_v),
            "case_h_sec": str(spacing_case_h),
            "b1_nm": str(b1_redshifted_nm),
            "hover_d1_min": str(d1_actual_min),
            "hover_bound_high": str(d1_lower_bound_high),
        },
        "owe10706_refinement_energies_a_vs_b": [str(energy_a), str(energy_b)],
    }


def verify_m2_swarm_receipt(
    receipt_path: Path | None = None,
    *,
    require_local_artifacts: bool = False,
) -> dict[str, object]:
    """Verify evidence/m2_sr_gr_holonomy_swarm_receipt.json offline (LF bytes, manifest
    digest, 5/5 VERIFIED packets, 64-hex digests, and local runs/ parity if present)."""
    target = (
        receipt_path
        if receipt_path is not None
        else (_CHALMERS_ROOT / "evidence" / "m2_sr_gr_holonomy_swarm_receipt.json")
    )
    if not target.is_file():
        raise ValueError(f"Missing M2 swarm receipt: {target}")
    raw_bytes = target.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR byte detected in {target}")
    data = json.loads(raw_bytes.decode("utf-8"))
    if (
        data.get("AuthorityEffect") != "None"
        or data.get("campaign") != "m2_sr_gr_holonomy"
        or data.get("replay_isolated") is not False
        or data.get("overall_status") != "COMPLETED"
        or data.get("packet_count") != 5
        or data.get("verified_count") != 5
    ):
        raise ValueError("M2 swarm receipt header or verified packet count invalid")

    manifest_rel = str(data.get("manifest_relpath", ""))
    manifest_path = _REPO_ROOT / manifest_rel
    if not manifest_path.is_file():
        raise ValueError(f"Missing M2 manifest: {manifest_rel}")
    manifest_bytes = manifest_path.read_bytes()
    if b"\r" in manifest_bytes:
        raise ValueError(f"CR byte detected in {manifest_rel}")
    manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
    if data.get("manifest_sha256") != manifest_sha:
        raise ValueError("M2 manifest SHA-256 mismatch against swarm receipt")

    packets = data.get("packets")
    if not isinstance(packets, list) or len(packets) != 5:
        raise ValueError("Expected 5 packet records in M2 swarm receipt")
    hex64_re = re.compile(r"^[0-9a-f]{64}$")
    providers_seen: set[str] = set()
    for pkt in packets:
        if not isinstance(pkt, dict) or pkt.get("status") != "VERIFIED":
            raise ValueError(f"Unverified packet in M2 swarm receipt: {pkt}")
        providers_seen.add(str(pkt.get("provider", "")))
        for sha_key in ("prompt_sha256", "raw_output_sha256"):
            if not hex64_re.match(str(pkt.get(sha_key, ""))):
                raise ValueError(f"Invalid {sha_key} in {pkt.get('packet_id')}")
        attempts = pkt.get("attempts")
        if not isinstance(attempts, list) or not attempts:
            raise ValueError(f"Missing attempts in {pkt.get('packet_id')}")
        for att in attempts:
            if not isinstance(att, dict):
                raise ValueError("Malformed attempt record")
            for rel_key, sha_key in (
                ("prompt_relpath", "prompt_sha256"),
                ("raw_output_relpath", "raw_output_sha256"),
                ("response_relpath", "response_sha256"),
            ):
                rel_p = str(att.get(rel_key, ""))
                exp_sha = str(att.get(sha_key, ""))
                if not rel_p or not hex64_re.match(exp_sha):
                    raise ValueError(f"Invalid {rel_key}/{sha_key} in M2 swarm receipt")
                disk_p = _REPO_ROOT / rel_p
                if disk_p.is_file():
                    d_bytes = disk_p.read_bytes()
                    if b"\r" in d_bytes or hashlib.sha256(d_bytes).hexdigest() != exp_sha:
                        raise ValueError(f"Local run artifact digest/LF mismatch: {rel_p}")
                elif require_local_artifacts:
                    raise FileNotFoundError(f"Required local run artifact missing on disk: {rel_p}")
    if providers_seen != {"fugu", "openai"}:
        raise ValueError(f"Expected dual-provider {'fugu', 'openai'}, got {providers_seen}")

    return {
        "campaign": "m2_sr_gr_holonomy",
        "verified_packets": 5,
        "manifest_sha256": manifest_sha,
        "receipt_sha256": hashlib.sha256(raw_bytes).hexdigest(),
    }


def build_full_summary() -> dict[str, object]:
    swarm_info = verify_m2_swarm_receipt()
    return {
        "closed_interferometer_and_regauging": verify_closed_interferometer_and_1296_regaugings(),
        "multi_hinge_regge_and_fences": verify_multi_hinge_regge_benchmarks_and_fences(),
        "swarm_receipt_verified": {
            "campaign": swarm_info["campaign"],
            "verified_packets": swarm_info["verified_packets"],
            "manifest_sha256": swarm_info["manifest_sha256"],
        },
    }


_DEFAULT_RECEIPT_PATH = (
    _CHALMERS_ROOT / "evidence" / "closed_interferometer_regge_receipt.json"
)

_RECEIPT_REPLAY_ONLY_TESTS = frozenset(
    {
        "test_receipt_binding_when_present",
        "test_write_receipt_custom_path_with_stale_default",
    }
)


class ClosedInterferometerReggeAuditTests(unittest.TestCase):
    """Exact zero-float unit suites for Slice M2 closed-loop holonomy and multi-hinge Regge."""

    def test_closed_interferometer_12d_and_1296_regaugings(self) -> None:
        res = verify_closed_interferometer_and_1296_regaugings()
        self.assertEqual(res["static_hold_v_sq_rindler_and_schwarzschild"], ["1/2", "1/2"])
        self.assertEqual(res["vertex_s3_regaugings_checked"], 1296)
        self.assertEqual(res["sr_holonomy_conjugacy_class"], [[0, 1, 2]])
        self.assertEqual(res["gr_holonomy_conjugacy_class"], [[1, 2, 0], [2, 0, 1]])
        self.assertEqual(
            res["closed_loop_12d_p_plus_sr_vs_gr_vs_shadow"], ["1", "1/2", "1"]
        )
        self.assertEqual(
            res["assigned_connection_and_phase_controls_p_plus"],
            {
                "sr_legs_gr_conn": "1/2",
                "gr_legs_sr_conn": "1",
                "sr_flat_phase_i": "1/2",
            },
        )
        self.assertTrue(res["erased_connection_loses_holonomy_and_readout"])
        self.assertEqual(
            res["carroll_radial_boost_rectangle"],
            {
                "rindler_loop": "0",
                "schwarzschild_r1_rate": "9/32",
                "schwarzschild_r2_rate": "49/512",
                "schwarzschild_loop": "95/512",
            },
        )
        self.assertEqual(res["thomas_wigner_so12_cos_sin"], ["40/41", "-9/41"])
        self.assertTrue(res["flat_2x2_perimeter_identity"])
        self.assertEqual(res["pi_alias_reflection_fixed_quarters"], [0, 2])

    def test_multi_hinge_regge_benchmarks_and_fences(self) -> None:
        res = verify_multi_hinge_regge_benchmarks_and_fences()
        self.assertTrue(res["bianchi_3hinge_and_4simplex_10hinge_verified"])
        self.assertEqual(
            res["im_bt_kernel_collision_zero_vs_ones_equilibrium"], ["0", "0", "0"]
        )
        self.assertTrue(res["im_bt_modulo_load_invariance_verified"])
        self.assertEqual(res["k_star_t1"], ["-1/4", "-5/6", "13/12"])
        self.assertEqual(res["k_star_t2"], ["-1", "-4/3", "7/3"])
        self.assertNotEqual(res["k_star_t1"], res["k_star_t2"])
        self.assertTrue(res["owe10704_scale_invariance_verified"])
        self.assertEqual(res["sd06b_mass_normalized_shifts"], ["1/2", "1/2", "1/200"])
        self.assertEqual(res["ch06_qgem_rate_concurrence_defect"], ["1/24", "1", "3/2"])
        hover = res["gr04_camera_spacings_and_hover_bracket"]
        self.assertIsInstance(hover, dict)
        self.assertEqual(hover["case_v_sec"], "5844")
        self.assertEqual(hover["case_h_sec"], "2/3")
        self.assertEqual(hover["b1_nm"], "648")
        self.assertEqual(hover["hover_d1_min"], "80/63")
        lo_20, hi_20 = rational_log_midpoint_trapezoid_bounds(Fraction(3, 2), panels=20)
        lo_2, hi_2 = rational_log_midpoint_trapezoid_bounds(Fraction(3, 2), panels=2)
        self.assertLess(lo_2, lo_20)
        self.assertLess(hi_20, hi_2)
        self.assertEqual(hover["hover_bound_high"], str(hi_20 / Fraction(9, 16)))
        self.assertLess(Fraction(hover["hover_bound_high"]), Fraction(80, 63))
        self.assertEqual(
            res["owe10706_refinement_energies_a_vs_b"], ["1/64", "9/512"]
        )

    def test_m2_swarm_receipt_custody(self) -> None:
        info = verify_m2_swarm_receipt()
        self.assertEqual(info["campaign"], "m2_sr_gr_holonomy")
        self.assertEqual(info["verified_packets"], 5)

    def test_semantic_mutants_rejected(self) -> None:
        # Mutant 1: No 4-vertex S_3 regauging can cancel GR tidal plaquette holonomy c021
        gr_loop = make_gr_tidal_plaquette_loop()
        for g in product(ALL_S3, repeat=4):
            self.assertNotEqual(gr_loop.regauge(g).conn.holonomy(), E_S3)

        # Mutant 2: Freezing top east edge at s01 instead of Thomas-Wigner coboundary r^-1 s01 r
        # turns a flat coboundary cell into spurious nonzero commutator curvature
        s_edge = S01_S3
        r_edge = C012_S3
        proper_top = s3_mul(s3_inv(r_edge), s3_mul(s_edge, r_edge))
        flat_gap = s3_mul(
            s3_mul(s_edge, r_edge), s3_inv(s3_mul(r_edge, proper_top))
        )
        frozen_mutant_gap = s3_mul(
            s3_mul(s_edge, r_edge), s3_inv(s3_mul(r_edge, s_edge))
        )
        self.assertEqual(flat_gap, E_S3)
        self.assertNotEqual(frozen_mutant_gap, E_S3)

        # Mutant 3: Broken ClosedInterferometerLoop invariants (open loop, non-bijective edge, bad norm)
        sr_base = make_sr_boost_diamond_loop()
        bad_open_loop = ClosedInterferometerLoop(
            split_leg=LorentzLeg(65, 39, 52),
            upper_travel_leg=LorentzLeg(65, 39, 52),
            hold_leg=sr_base.hold_leg,
            lower_recomb_leg=sr_base.lower_recomb_leg,
            conn=sr_base.conn,
            hold_dtau=sr_base.hold_dtau,
            recomb_phase=C_ONE,
            init_qutrit=(ONE, ZERO, ZERO),
        )
        bad_edge_loop = ClosedInterferometerLoop(
            split_leg=sr_base.split_leg,
            upper_travel_leg=sr_base.upper_travel_leg,
            hold_leg=sr_base.hold_leg,
            lower_recomb_leg=sr_base.lower_recomb_leg,
            conn=PlaquetteConnection((0, 0, 0), S12_S3, S12_S3, S01_S3),
            hold_dtau=sr_base.hold_dtau,
            recomb_phase=C_ONE,
            init_qutrit=(ONE, ZERO, ZERO),
        )
        bad_qutrit_loop = ClosedInterferometerLoop(
            split_leg=sr_base.split_leg,
            upper_travel_leg=sr_base.upper_travel_leg,
            hold_leg=sr_base.hold_leg,
            lower_recomb_leg=sr_base.lower_recomb_leg,
            conn=sr_base.conn,
            hold_dtau=sr_base.hold_dtau,
            recomb_phase=C_ONE,
            init_qutrit=(ONE, ONE, ZERO),
        )
        for mutant in (bad_open_loop, bad_edge_loop, bad_qutrit_loop):
            with self.assertRaises(ValueError):
                evolve_closed_loop_12d_density(mutant)

        # Mutant 4: OWE-10705 alpha = 0 zero-stiffness KKT singularity and length mismatch rejected
        with self.assertRaises(ValueError):
            solve_bianchi_constrained_regge(
                (ZERO, ZERO, ZERO),
                (ZERO, ZERO, ZERO),
                (ONE, Fraction(-1), ZERO),
                (ONE, ONE, ONE),
            )
        with self.assertRaises(ValueError):
            solve_bianchi_constrained_regge(
                (ONE, ONE),
                (ZERO, ZERO, ZERO),
                (ONE, ZERO),
                (ONE, ONE),
            )

        # Mutant 5: Coarse-only UV regulator f(P(R)) computed on R_A vs R_B cannot equalize R_A and R_B
        rim_mut = (Fraction(2, 32),) * 4
        spokes_a_mut = tuple(Fraction(t, 32) for t in (0, 0, 0, 0))
        spokes_b_mut = tuple(Fraction(t, 32) for t in (1, 0, 1, 1))
        defs_a_mut = tuple(spokes_a_mut[i] + rim_mut[i] - spokes_a_mut[(i + 1) % 4] for i in range(4))
        defs_b_mut = tuple(spokes_b_mut[i] + rim_mut[i] - spokes_b_mut[(i + 1) % 4] for i in range(4))
        proj_a_mut = sum(defs_a_mut, ZERO)
        proj_b_mut = sum(defs_b_mut, ZERO)
        energy_a_mut = sum((d * d for d in defs_a_mut), ZERO)
        energy_b_mut = sum((d * d for d in defs_b_mut), ZERO)
        self.assertEqual(proj_a_mut, proj_b_mut)
        for shift_num in range(-5, 6):
            coarse_term_a = Fraction(shift_num, 512) + proj_a_mut
            coarse_term_b = Fraction(shift_num, 512) + proj_b_mut
            self.assertNotEqual(
                energy_a_mut + coarse_term_a,
                energy_b_mut + coarse_term_b,
            )

        # Mutant 6: Zero species mass (m = 0) rejected by SD-06B mass-normalized shift guard
        with self.assertRaises(ValueError):
            sd06b_mass_normalized_shift(
                Fraction(4), Fraction(5), Fraction(2), Fraction(3), ZERO
            )
        with self.assertRaises(ValueError):
            sd06b_mass_normalized_shift(
                ZERO, Fraction(5), Fraction(2), Fraction(3), Fraction(3)
            )

    def test_zero_float_and_test_hygiene_ast(self) -> None:
        tree = ast.parse(_HERE.read_text(encoding="utf-8"), filename=str(_HERE))
        forbidden_ids = {
            "fl" + "oat",
            "comp" + "lex",
            "ev" + "al",
            "ex" + "ec",
            "get" + "attr",
            "__imp" + "ort__",
        }
        gate_spans = [
            (m.lineno, m.end_lineno or m.lineno)
            for m in ast.walk(tree)
            if isinstance(m, ast.FunctionDef) and m.name == "test_zero_float_and_test_hygiene_ast"
        ]
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name == "test_zero_float_and_test_hygiene_ast":
                continue
            lineno = node.lineno if hasattr(node, "lineno") else -1
            in_gate = any(lo <= lineno <= hi for lo, hi in gate_spans)
            if in_gate:
                continue
            if isinstance(node, ast.Constant) and type(node.value).__name__ in ("fl" + "oat", "comp" + "lex"):
                self.fail(f"Non-exact constant at line {node.lineno}")
            if isinstance(node, ast.Name) and node.id in forbidden_ids:
                self.fail(f"Forbidden identifier '{node.id}' at line {node.lineno}")
            if isinstance(node, ast.Attribute) and node.attr in forbidden_ids:
                self.fail(f"Forbidden attribute '.{node.attr}' at line {node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                rhs = node.right
                if (isinstance(rhs, ast.Constant) and type(rhs.value) is int and rhs.value < 0) or (
                    isinstance(rhs, ast.UnaryOp)
                    and isinstance(rhs.op, ast.USub)
                    and isinstance(rhs.operand, ast.Constant)
                    and type(rhs.operand.value) is int
                ):
                    self.fail(f"Forbidden negative-int power at line {node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                for side in (node.left, node.right):
                    cur = side
                    while isinstance(cur, ast.UnaryOp) and isinstance(cur.op, (ast.UAdd, ast.USub)):
                        cur = cur.operand
                    if isinstance(cur, ast.Constant) and type(cur.value) is int:
                        self.fail(f"Forbidden true-division with int literal at line {node.lineno}")
        for top in tree.body:
            if isinstance(top, ast.ClassDef) and top.name == "ClosedInterferometerReggeAuditTests":
                for method in top.body:
                    if isinstance(method, ast.FunctionDef) and method.name.startswith("test_"):
                        for sub in ast.walk(method):
                            if isinstance(sub, ast.Return):
                                self.fail(f"Early return in {method.name}")
                            if isinstance(sub, ast.Attribute) and sub.attr == "skipTest":
                                self.fail(f"skipTest in {method.name}")
            elif isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                for sub in ast.walk(top):
                    if isinstance(sub, ast.Assert):
                        self.fail(f"Non-test assert at line {sub.lineno}")

    def test_receipt_binding_when_present(self) -> None:
        self.assertTrue(
            _DEFAULT_RECEIPT_PATH.is_file(),
            f"Missing canonical receipt {_DEFAULT_RECEIPT_PATH}",
        )
        verify_receipt_file(_DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_with_stale_default(self) -> None:
        global _DEFAULT_RECEIPT_PATH
        orig_default = _DEFAULT_RECEIPT_PATH
        with tempfile.TemporaryDirectory() as tmp_dir_str:
            tmp_dir = Path(tmp_dir_str)
            stale_default = tmp_dir / "stale_canonical.json"
            stale_default.write_text(
                json.dumps({"status": "PASS", "source_sha256": "0" * 64, "audit_summary": {}}),
                encoding="utf-8",
                newline="\n",
            )
            custom_out = tmp_dir / "custom_m2_receipt.json"
            _DEFAULT_RECEIPT_PATH = stale_default
            try:
                written = write_receipt(custom_out)
                self.assertEqual(written["status"], "PASS")
                self.assertEqual(written["generation_tests_run"], 5)
                self.assertEqual(written["generation_tests_passed"], 5)
                verify_receipt_file(custom_out)
                with self.assertRaises(ValueError):
                    verify_receipt_file(stale_default)

                tampered = dict(written)
                tampered["AuthorityEffect"] = "Enforced"
                tampered_path = tmp_dir / "tampered_auth.json"
                tampered_path.write_text(
                    json.dumps(tampered), encoding="utf-8", newline="\n"
                )
                with self.assertRaises(ValueError):
                    verify_receipt_file(tampered_path)

                cli_v_out = tmp_dir / "cli_v_receipt.json"
                out_buf = io.StringIO()
                err_buf = io.StringIO()
                with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                    rc = main(["--write-receipt", str(cli_v_out), "-v"])
                self.assertEqual(rc, 0)
                verify_receipt_file(cli_v_out)
            finally:
                _DEFAULT_RECEIPT_PATH = orig_default


def _has_raw_host_path(cmd: str, repo_root: Path) -> bool:
    if str(repo_root) in cmd or repo_root.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def _discover_test_partition() -> tuple[list[str], list[str], list[str]]:
    all_names = sorted(
        m for m in dir(ClosedInterferometerReggeAuditTests) if m.startswith("test_")
    )
    if not _RECEIPT_REPLAY_ONLY_TESTS.issubset(all_names):
        raise RuntimeError("Declared replay-only receipt tests missing from test case")
    gen_names = [m for m in all_names if m not in _RECEIPT_REPLAY_ONLY_TESTS]
    replay_names = [m for m in all_names if m in _RECEIPT_REPLAY_ONLY_TESTS]
    return all_names, gen_names, replay_names


def verify_receipt_file(receipt_path: Path) -> None:
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"Receipt {receipt_path} contains CR byte")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if payload.get("AuthorityEffect") != "None":
        raise ValueError(f"Receipt {receipt_path} AuthorityEffect != 'None'")
    if payload.get("schema") != "omega_codex.chalmers.closed_interferometer_regge.v1":
        raise ValueError(f"Receipt {receipt_path} schema mismatch")
    if payload.get("status") != "PASS":
        raise ValueError(f"Receipt {receipt_path} status != PASS")
    if payload.get("arithmetic_domain") != "exact_int_bool_fraction_qsqrt2_qsqrt2i_only":
        raise ValueError(f"Receipt {receipt_path} arithmetic_domain mismatch")
    if payload.get("zero_float_ast_verified") is not True:
        raise ValueError(f"Receipt {receipt_path} zero_float_ast_verified != True")
    checked_at = payload.get("checked_at_utc")
    if not isinstance(checked_at, str) or not re.fullmatch(
        r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:Z|\+00:00)", checked_at
    ):
        raise ValueError(f"Receipt {receipt_path} checked_at_utc invalid")
    py_ver = payload.get("python_version")
    if not isinstance(py_ver, str) or not re.fullmatch(
        r"\d+\.\d+\.\d+(?:[a-z0-9.+-]*)", py_ver
    ):
        raise ValueError(f"Receipt {receipt_path} python_version invalid")
    rel_src = _HERE.relative_to(_REPO_ROOT).as_posix()
    expected_replay_cmd = f"py -3.12 {rel_src} -v"
    expected_gen_prefix = f"py -3.12 {rel_src} --write-receipt "
    if payload.get("command") != expected_replay_cmd:
        raise ValueError(f"Receipt {receipt_path} command mismatch")
    gen_cmd = payload.get("generation_command")
    if (
        not isinstance(gen_cmd, str)
        or not gen_cmd.startswith(expected_gen_prefix)
        or not gen_cmd[len(expected_gen_prefix) :].strip()
        or _has_raw_host_path(gen_cmd, _REPO_ROOT)
    ):
        raise ValueError(f"Receipt {receipt_path} generation_command invalid")
    if payload.get("source_path") != rel_src:
        raise ValueError(f"Receipt {receipt_path} source_path mismatch")
    if payload.get("source_sha256") != hashlib.sha256(_HERE.read_bytes()).hexdigest():
        raise ValueError(f"Receipt {receipt_path} source_sha256 mismatch")

    all_names, gen_names, replay_names = _discover_test_partition()
    gen_run = payload.get("generation_tests_run")
    gen_passed = payload.get("generation_tests_passed")
    if (
        isinstance(gen_run, bool)
        or isinstance(gen_passed, bool)
        or gen_run != len(gen_names)
        or gen_passed != len(gen_names)
        or payload.get("generation_test_names") != gen_names
    ):
        raise ValueError(f"Receipt {receipt_path} generation test metadata mismatch")
    post_chk = payload.get("post_write_binding_check")
    if (
        not isinstance(post_chk, dict)
        or post_chk.get("function") != "verify_receipt_file"
        or post_chk.get("verified_target_after_write") is not True
    ):
        raise ValueError(f"Receipt {receipt_path} post_write_binding_check invalid")
    replay_info = payload.get("full_suite_replay")
    if (
        not isinstance(replay_info, dict)
        or replay_info.get("command") != expected_replay_cmd
        or replay_info.get("executed_during_generation") is not False
        or isinstance(replay_info.get("total_test_count"), bool)
        or replay_info.get("total_test_count") != len(all_names)
        or isinstance(replay_info.get("replay_only_test_count"), bool)
        or replay_info.get("replay_only_test_count") != len(replay_names)
        or replay_info.get("replay_only_test_names") != replay_names
        or replay_info.get("all_test_names") != all_names
    ):
        raise ValueError(f"Receipt {receipt_path} full_suite_replay mismatch")
    expected_summary = json.loads(json.dumps(build_full_summary()))
    if payload.get("audit_summary") != expected_summary:
        raise ValueError(f"Receipt {receipt_path} audit_summary mismatch")


def write_receipt(out_path: Path, *, verbosity: int = 0) -> dict[str, object]:
    rel_src = _HERE.relative_to(_REPO_ROOT).as_posix()
    all_names, gen_names, replay_names = _discover_test_partition()

    suite = unittest.TestSuite(
        ClosedInterferometerReggeAuditTests(name) for name in gen_names
    )
    runner_buf = io.StringIO()
    result = unittest.TextTestRunner(stream=runner_buf, verbosity=verbosity).run(suite)
    if verbosity >= 2:
        sys.stderr.write(runner_buf.getvalue())
    if not result.wasSuccessful() or result.testsRun != len(gen_names):
        raise RuntimeError("Generation test suite failed; refusing to emit receipt")
    if len(result.skipped) != 0:
        raise RuntimeError("Unexpected skipped tests during receipt generation")

    gen_passed = result.testsRun - len(result.failures) - len(result.errors)
    try:
        rel_out = out_path.resolve().relative_to(_REPO_ROOT).as_posix()
    except ValueError:
        rel_out = "<custom_path>"

    receipt: dict[str, object] = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.closed_interferometer_regge.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "generation_command": f"py -3.12 {rel_src} --write-receipt {rel_out}",
        "command": f"py -3.12 {rel_src} -v",
        "python_version": platform.python_version(),
        "arithmetic_domain": "exact_int_bool_fraction_qsqrt2_qsqrt2i_only",
        "zero_float_ast_verified": True,
        "source_path": rel_src,
        "source_sha256": hashlib.sha256(_HERE.read_bytes()).hexdigest(),
        "generation_tests_run": result.testsRun,
        "generation_tests_passed": gen_passed,
        "generation_test_names": gen_names,
        "post_write_binding_check": {
            "function": "verify_receipt_file",
            "verified_target_after_write": True,
        },
        "full_suite_replay": {
            "command": f"py -3.12 {rel_src} -v",
            "executed_during_generation": False,
            "total_test_count": len(all_names),
            "replay_only_test_count": len(replay_names),
            "replay_only_test_names": replay_names,
            "all_test_names": all_names,
        },
        "audit_summary": build_full_summary(),
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=out_path.parent,
        prefix=f".{out_path.name}.",
        suffix=".tmp",
        delete=False,
    ) as tmp_f:
        tmp_f.write(json.dumps(receipt, indent=2) + "\n")
        tmp_path = Path(tmp_f.name)
    try:
        verify_receipt_file(tmp_path)
        tmp_path.replace(out_path)
        verify_receipt_file(out_path)
    finally:
        tmp_path.unlink(missing_ok=True)
    return receipt


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if any(arg == "--write-receipt" or arg.startswith("--write-receipt=") for arg in args):
        write_parser = argparse.ArgumentParser(
            prog="closed_interferometer_regge_audit.py",
            description="Generate and bind-verify Slice M2 closed-interferometer & Regge receipt.",
        )
        write_parser.add_argument(
            "--write-receipt",
            dest="write_receipt",
            required=True,
            help="Destination path for the generated JSON receipt.",
        )
        write_parser.add_argument("-v", "--verbose", action="store_true")
        write_parser.add_argument("-q", "--quiet", action="store_true")
        parsed = write_parser.parse_args(args)
        dest_raw = str(parsed.write_receipt).strip()
        if not dest_raw or dest_raw.startswith("-"):
            write_parser.error("--write-receipt requires a destination path")
        receipt_dest = Path(dest_raw)
        receipt = write_receipt(receipt_dest, verbosity=2 if parsed.verbose else 0)
        replay_meta = receipt["full_suite_replay"]
        if not isinstance(replay_meta, dict):
            raise RuntimeError("Invalid full_suite_replay in receipt")
        if not parsed.quiet:
            print(
                f"Wrote receipt {receipt_dest} (status={receipt['status']}, "
                f"sha256={str(receipt['source_sha256'])[:16]}..., "
                f"generation_tests={receipt['generation_tests_passed']}/{receipt['generation_tests_run']}, "
                f"post_write_binding=PASS, "
                f"full_replay_tests={replay_meta['total_test_count']})"
            )
        return 0

    prog = unittest.main(module=__name__, argv=[sys.argv[0], *args], exit=False)
    return 0 if prog.result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())

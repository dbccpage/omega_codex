#!/usr/bin/env python3
"""Exact zero-floating-point verifier for ManyShadowsUnifiedCarrier (UM-06A):
Unified Enacted Carrier Pi, Cross-Shadow Non-Interference, N2 Terms-Erasure
Non-Recovery, and Selective Kraus (EnactedCarrierPi x Bool) Product-Lift Invariance.

Standard library only; exact int, bool, fractions.Fraction, QSqrt2, and QSqrt2I
arithmetic. Zero non-exact numeric AST nodes.

Run full suite (generation + receipt replay):
    py -3.12 experiments/ana_000_to_chalmers/code/python/many_shadows_unified_carrier.py -v
Emit receipt:
    py -3.12 experiments/ana_000_to_chalmers/code/python/many_shadows_unified_carrier.py --write-receipt experiments/ana_000_to_chalmers/evidence/many_shadows_unified_carrier_receipt.json
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass, replace
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import importlib.util
import io
from itertools import product
import json
from pathlib import Path
import platform
import re
import sys
import tempfile
from types import ModuleType
from typing import Callable
import unittest

_HERE = Path(__file__).resolve()
_PYTHON_DIR = _HERE.parent
_CHALMERS_ROOT = _HERE.parents[2]
_REPO_ROOT = _HERE.parents[4]
_DEFAULT_RECEIPT_PATH = (
    _CHALMERS_ROOT / "evidence" / "many_shadows_unified_carrier_receipt.json"
)
_DEFAULT_SWARM_RECEIPT_PATH = (
    _CHALMERS_ROOT / "evidence" / "m3_unified_carrier_pi_swarm_receipt.json"
)
_M3_MANIFEST_RELPATH = "experiments/ana_000_to_chalmers/manifests/m3_unified_carrier_pi_manifest.json"
_DEFAULT_M3_BUNDLE_PATH = (
    _CHALMERS_ROOT / "evidence" / "m3_swarm_runs_bundle.tar.gz"
)


def _load_swarm_module() -> ModuleType:
    for key in (
        "experiments.chalmers.code.python.run_chalmers_derivation_swarm",
        "run_chalmers_derivation_swarm",
    ):
        existing = sys.modules.get(key)
        if existing is not None:
            return existing
    mod_path = _PYTHON_DIR / "run_chalmers_derivation_swarm.py"
    spec = importlib.util.spec_from_file_location(
        "run_chalmers_derivation_swarm", mod_path
    )
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["run_chalmers_derivation_swarm"] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop("run_chalmers_derivation_swarm", None)
        raise
    return mod


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ============================================================================
# 1. Exact Algebraic Rings `QSqrt2` and `QSqrt2I` (Mirroring `Chalmers.Core`)
# ============================================================================


@dataclass(frozen=True)
class QSqrt2:
    a: int
    b: int

    def __post_init__(self) -> None:
        if isinstance(self.a, bool) or isinstance(self.b, bool):
            raise TypeError("QSqrt2 coefficients must be exact int, not bool")

    def add(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a + other.a, self.b + other.b)

    def neg(self) -> QSqrt2:
        return QSqrt2(-self.a, -self.b)

    def sub(self, other: QSqrt2) -> QSqrt2:
        return self.add(other.neg())

    def mul(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def is_non_neg(self) -> bool:
        if self.a >= 0:
            if self.b >= 0:
                return True
            return 2 * self.b * self.b <= self.a * self.a
        if self.b >= 0:
            return self.a * self.a <= 2 * self.b * self.b
        return False

    def is_pos(self) -> bool:
        return self.is_non_neg() and (self.a != 0 or self.b != 0)

    def le(self, other: QSqrt2) -> bool:
        return other.sub(self).is_non_neg()

    def lt(self, other: QSqrt2) -> bool:
        return other.sub(self).is_pos()

    def to_pair(self) -> list[int]:
        return [self.a, self.b]


Q2_ZERO = QSqrt2(0, 0)
Q2_ONE = QSqrt2(1, 0)
Q2_TWO = QSqrt2(2, 0)
Q2_SQRT2 = QSqrt2(0, 1)


@dataclass(frozen=True)
class QSqrt2I:
    re: QSqrt2
    im: QSqrt2

    def add(self, other: QSqrt2I) -> QSqrt2I:
        return QSqrt2I(self.re.add(other.re), self.im.add(other.im))

    def sub(self, other: QSqrt2I) -> QSqrt2I:
        return QSqrt2I(self.re.sub(other.re), self.im.sub(other.im))

    def mul(self, other: QSqrt2I) -> QSqrt2I:
        return QSqrt2I(
            self.re.mul(other.re).sub(self.im.mul(other.im)),
            self.re.mul(other.im).add(self.im.mul(other.re)),
        )

    def conj(self) -> QSqrt2I:
        return QSqrt2I(self.re, self.im.neg())

    def norm_sq(self) -> QSqrt2:
        return self.re.mul(self.re).add(self.im.mul(self.im))

    def to_quad(self) -> list[int]:
        return [self.re.a, self.re.b, self.im.a, self.im.b]


C_ZERO = QSqrt2I(Q2_ZERO, Q2_ZERO)
C_ONE = QSqrt2I(Q2_ONE, Q2_ZERO)
C_IMAG = QSqrt2I(Q2_ZERO, Q2_ONE)
C_NEG_ONE = QSqrt2I(Q2_ONE.neg(), Q2_ZERO)
C_NEG_IMAG = QSqrt2I(Q2_ZERO, Q2_ONE.neg())


# ============================================================================
# 2. `S3`, `PhaseMu4`, `mRefl`, `EnactedCarrierPi` & `PiShadowTerms`
# ============================================================================

S3Perm = tuple[int, int, int]

S3_TABLE: dict[str, S3Perm] = {
    "e": (0, 1, 2),
    "s01": (1, 0, 2),
    "s12": (0, 2, 1),
    "s02": (2, 1, 0),
    "c012": (1, 2, 0),
    "c021": (2, 0, 1),
}
PERM_TO_S3: dict[S3Perm, str] = {v: k for k, v in S3_TABLE.items()}
ALL_S3_NAMES: tuple[str, ...] = ("e", "s01", "s12", "s02", "c012", "c021")


def eval_s3(g: str, idx: int) -> int:
    return S3_TABLE[g][idx]


def mul_s3(p: str, q: str) -> str:
    triple: S3Perm = (
        eval_s3(p, eval_s3(q, 0)),
        eval_s3(p, eval_s3(q, 1)),
        eval_s3(p, eval_s3(q, 2)),
    )
    return PERM_TO_S3[triple]


def inv_s3(g: str) -> str:
    if g == "c012":
        return "c021"
    if g == "c021":
        return "c012"
    return g


PHASE_RE_INT: dict[str, int] = {
    "p1": 1,
    "pI": 0,
    "pNeg1": -1,
    "pNegI": 0,
}


@dataclass(frozen=True)
class LorentzLeg:
    dt: int
    dx: int
    dtau: int

    def valid_timelike(self) -> bool:
        return (
            self.dtau * self.dtau + self.dx * self.dx == self.dt * self.dt
            and self.dtau > 0
            and self.dt > 0
        )


@dataclass(frozen=True)
class VertexGauge:
    g0: str
    g1: str
    g2: str
    g3: str


@dataclass(frozen=True)
class PlaquetteConnection:
    u_split: str
    u_upper: str
    u_hold: str
    u_lower: str

    def regauge(self, g: VertexGauge) -> PlaquetteConnection:
        return PlaquetteConnection(
            u_split=mul_s3(mul_s3(g.g1, self.u_split), inv_s3(g.g0)),
            u_upper=mul_s3(mul_s3(g.g2, self.u_upper), inv_s3(g.g1)),
            u_hold=mul_s3(mul_s3(g.g3, self.u_hold), inv_s3(g.g2)),
            u_lower=mul_s3(mul_s3(g.g0, self.u_lower), inv_s3(g.g3)),
        )

    def holonomy(self) -> str:
        return mul_s3(
            self.u_lower,
            mul_s3(self.u_hold, mul_s3(self.u_upper, self.u_split)),
        )


@dataclass(frozen=True)
class ErasedConnectionLoopRecord:
    split_leg: LorentzLeg
    upper_travel_leg: LorentzLeg
    hold_leg: LorentzLeg
    lower_recomb_leg: LorentzLeg
    recomb_phase: str


@dataclass(frozen=True)
class PiShadowTerms:
    qm_phase_terms: bool
    sr_causal_terms: bool
    gr_holonomy_terms: bool
    mind_locus_terms: bool


FULL_SHADOW_TERMS = PiShadowTerms(True, True, True, True)
BARE_SHADOW_TERMS = PiShadowTerms(False, False, False, False)
QM_STRIPPED_TERMS = PiShadowTerms(False, True, True, True)
SR_STRIPPED_TERMS = PiShadowTerms(True, False, True, True)
GR_STRIPPED_TERMS = PiShadowTerms(True, True, False, True)
MIND_STRIPPED_TERMS = PiShadowTerms(True, True, True, False)

ALL_REFL_MODES: tuple[str, ...] = ("direct", "inverted", "faultZ")


def eval_refl_mode(mode: str, x: bool, z: bool) -> bool:
    if mode == "direct":
        return x
    if mode == "inverted":
        return not x
    if mode == "faultZ":
        return z
    raise ValueError(f"Unknown ReflMode: {mode!r}")


def classify_mode(rho: str) -> str:
    a = eval_refl_mode(rho, True, False)
    b = eval_refl_mode(rho, True, True)
    if a and b:
        return "direct"
    if (not a) and (not b):
        return "inverted"
    if (not a) and b:
        return "faultZ"
    return "direct"


@dataclass(frozen=True)
class ReflInput:
    kind: str
    b1: bool = False
    b2: bool = False
    target: str = "direct"


ALL_REFL_INPUTS_12: tuple[ReflInput, ...] = (
    ReflInput("eval", False, False),
    ReflInput("eval", False, True),
    ReflInput("eval", True, False),
    ReflInput("eval", True, True),
    ReflInput("warrant", False, False),
    ReflInput("warrant", False, True),
    ReflInput("warrant", True, False),
    ReflInput("warrant", True, True),
    ReflInput("perturb", target="direct"),
    ReflInput("perturb", target="inverted"),
    ReflInput("perturb", target="faultZ"),
    ReflInput("selfAudit"),
)


@dataclass(frozen=True)
class ReflState9:
    rho: str
    self_tag: str


def m_refl_step(state: ReflState9, inp: ReflInput) -> ReflState9:
    if inp.kind == "eval":
        return state
    if inp.kind == "warrant":
        if inp.b2:
            new_rho = "direct" if inp.b1 else "inverted"
            return ReflState9(new_rho, classify_mode(new_rho))
        return state
    if inp.kind == "perturb":
        return ReflState9(inp.target, state.self_tag)
    if inp.kind == "selfAudit":
        return ReflState9(state.rho, classify_mode(state.rho))
    raise ValueError(f"Unknown ReflInput kind: {inp.kind!r}")


@dataclass(frozen=True)
class EnactedCarrierPi:
    occ_left: int
    occ_right: int
    carried_touch: bool
    split_leg: LorentzLeg
    upper_travel_leg: LorentzLeg
    hold_leg: LorentzLeg
    lower_recomb_leg: LorentzLeg
    conn: PlaquetteConnection
    recomb_phase: str
    base_qutrit: int
    qm_ghz_quantum_num8: QSqrt2
    qm_ghz_classical_cap8: QSqrt2
    qm_locus_b_marginal: QSqrt2I
    locus_a_stamp: bool
    locus_b_stamp: bool
    refl_state: ReflState9
    announced_cmd: str

    def closed_loop_p_plus_num4(self) -> int:
        overlap = 1 if eval_s3(self.conn.holonomy(), self.base_qutrit) == self.base_qutrit else 0
        return 2 + 2 * PHASE_RE_INT[self.recomb_phase] * overlap

    def proper_time_diff(self) -> int:
        return (self.split_leg.dtau + self.upper_travel_leg.dtau) - (
            self.hold_leg.dtau + self.lower_recomb_leg.dtau
        )

    def regauge(self, g: VertexGauge) -> EnactedCarrierPi:
        return replace(
            self,
            conn=self.conn.regauge(g),
            base_qutrit=eval_s3(g.g0, self.base_qutrit),
        )

    def mind_local_step(self, new_stamp_a: bool, inp: ReflInput) -> EnactedCarrierPi:
        return replace(
            self,
            locus_a_stamp=new_stamp_a,
            refl_state=m_refl_step(self.refl_state, inp),
        )

    def locus_b_step(self, new_stamp_b: bool) -> EnactedCarrierPi:
        return replace(self, locus_b_stamp=new_stamp_b)


def erase_carrier_connection(pi: EnactedCarrierPi) -> ErasedConnectionLoopRecord:
    return ErasedConnectionLoopRecord(
        split_leg=pi.split_leg,
        upper_travel_leg=pi.upper_travel_leg,
        hold_leg=pi.hold_leg,
        lower_recomb_leg=pi.lower_recomb_leg,
        recomb_phase=pi.recomb_phase,
    )


@dataclass(frozen=True)
class QMShadowView:
    active_win_num8: QSqrt2
    locus_b_marginal: QSqrt2I
    recomb_phase: str | None


@dataclass(frozen=True)
class SRShadowView:
    coord_spans: tuple[
        tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]
    ]
    proper_time_diff: int | None


@dataclass(frozen=True)
class GRShadowView:
    coord_spans: tuple[
        tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]
    ]
    erased_loop: ErasedConnectionLoopRecord | None
    assigned_holonomy: str | None
    detector_p_plus_num4: int | None


@dataclass(frozen=True)
class MindShadowView:
    active_tag: str
    locus_a_stamp: bool | None
    carried_touch: bool | None


def project_qm(terms: PiShadowTerms, pi: EnactedCarrierPi) -> QMShadowView:
    return QMShadowView(
        active_win_num8=(
            pi.qm_ghz_quantum_num8
            if terms.qm_phase_terms
            else pi.qm_ghz_classical_cap8
        ),
        locus_b_marginal=pi.qm_locus_b_marginal,
        recomb_phase=pi.recomb_phase if terms.qm_phase_terms else None,
    )


def project_sr(terms: PiShadowTerms, pi: EnactedCarrierPi) -> SRShadowView:
    return SRShadowView(
        coord_spans=(
            (pi.split_leg.dt, pi.split_leg.dx),
            (pi.upper_travel_leg.dt, pi.upper_travel_leg.dx),
            (pi.hold_leg.dt, pi.hold_leg.dx),
            (pi.lower_recomb_leg.dt, pi.lower_recomb_leg.dx),
        ),
        proper_time_diff=pi.proper_time_diff() if terms.sr_causal_terms else None,
    )


def project_gr(terms: PiShadowTerms, pi: EnactedCarrierPi) -> GRShadowView:
    return GRShadowView(
        coord_spans=(
            (pi.split_leg.dt, pi.split_leg.dx),
            (pi.upper_travel_leg.dt, pi.upper_travel_leg.dx),
            (pi.hold_leg.dt, pi.hold_leg.dx),
            (pi.lower_recomb_leg.dt, pi.lower_recomb_leg.dx),
        ),
        erased_loop=(
            erase_carrier_connection(pi)
            if (terms.sr_causal_terms and terms.qm_phase_terms)
            else None
        ),
        assigned_holonomy=pi.conn.holonomy() if terms.gr_holonomy_terms else None,
        detector_p_plus_num4=(
            pi.closed_loop_p_plus_num4() if terms.gr_holonomy_terms else None
        ),
    )


def project_mind(terms: PiShadowTerms, pi: EnactedCarrierPi) -> MindShadowView:
    return MindShadowView(
        active_tag=(
            classify_mode(pi.refl_state.rho)
            if terms.mind_locus_terms
            else pi.announced_cmd
        ),
        locus_a_stamp=pi.locus_a_stamp if terms.mind_locus_terms else None,
        carried_touch=pi.carried_touch if terms.mind_locus_terms else None,
    )


PI_STAR_FLAT = EnactedCarrierPi(
    occ_left=0,
    occ_right=1,
    carried_touch=True,
    split_leg=LorentzLeg(65, 39, 52),
    upper_travel_leg=LorentzLeg(65, -39, 52),
    hold_leg=LorentzLeg(65, -25, 60),
    lower_recomb_leg=LorentzLeg(65, 25, 60),
    conn=PlaquetteConnection("s01", "s12", "s12", "s01"),
    recomb_phase="p1",
    base_qutrit=0,
    qm_ghz_quantum_num8=QSqrt2(5, 1),
    qm_ghz_classical_cap8=QSqrt2(6, 0),
    qm_locus_b_marginal=C_ONE,
    locus_a_stamp=True,
    locus_b_stamp=False,
    refl_state=ReflState9("faultZ", "direct"),
    announced_cmd="direct",
)

PI_STAR_TIDAL = replace(
    PI_STAR_FLAT,
    conn=PlaquetteConnection("s12", "s01", "s12", "s01"),
)

QM_WITNESS_B = replace(PI_STAR_FLAT, qm_ghz_quantum_num8=QSqrt2(6, 0))
SR_WITNESS_B = replace(PI_STAR_FLAT, hold_leg=LorentzLeg(65, -25, 52))
MIND_WITNESS_B = replace(
    PI_STAR_FLAT,
    locus_a_stamp=False,
    carried_touch=False,
    refl_state=ReflState9("inverted", "direct"),
)


# ============================================================================
# 3. Exact 2-Locus `QSqrt2I` Density-Matrix No-Signaling & Selective Kraus Lift
# ============================================================================

QMat = tuple[tuple[QSqrt2I, ...], ...]


def qmat_mul(a: QMat, b: QMat) -> QMat:
    r = len(a)
    k_len = len(b)
    c_len = len(b[0])
    rows: list[tuple[QSqrt2I, ...]] = []
    for i in range(r):
        row: list[QSqrt2I] = []
        for j in range(c_len):
            acc = C_ZERO
            for k in range(k_len):
                acc = acc.add(a[i][k].mul(b[k][j]))
            row.append(acc)
        rows.append(tuple(row))
    return tuple(rows)


def qmat_dag(a: QMat) -> QMat:
    r = len(a)
    c_len = len(a[0])
    return tuple(
        tuple(a[i][j].conj() for i in range(r))
        for j in range(c_len)
    )


def qmat_kron(a: QMat, b: QMat) -> QMat:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    rows: list[tuple[QSqrt2I, ...]] = []
    for ia in range(ra):
        for ib in range(rb):
            row: list[QSqrt2I] = []
            for ja in range(ca):
                for jb in range(cb):
                    row.append(a[ia][ja].mul(b[ib][jb]))
            rows.append(tuple(row))
    return tuple(rows)


def partial_trace_locus_a_4x4(rho_ab: QMat) -> QMat:
    """Trace out 2-level locus A from a 4x4 joint QSqrt2I matrix, returning 2x2 rho_B."""
    rows: list[tuple[QSqrt2I, ...]] = []
    for ib in range(2):
        row: list[QSqrt2I] = []
        for jb in range(2):
            s = rho_ab[0 * 2 + ib][0 * 2 + jb].add(rho_ab[1 * 2 + ib][1 * 2 + jb])
            row.append(s)
        rows.append(tuple(row))
    return tuple(rows)


SelectiveRow = tuple[bool, tuple[EnactedCarrierPi, bool], Fraction]
SelectiveInstrument = Callable[
    [str, tuple[EnactedCarrierPi, bool]], tuple[SelectiveRow, ...]
]


def pi_example_instrument(
    action: str, state: tuple[EnactedCarrierPi, bool]
) -> tuple[SelectiveRow, ...]:
    pi, bit = state
    g = VertexGauge("s01", "c012", "s12", "e") if action == "A" else VertexGauge("c021", "e", "s02", "s01")
    inp = ReflInput("selfAudit") if action == "A" else ReflInput("warrant", True, True)
    st_a = action == "A"
    return (
        (False, (pi.regauge(g), not bit), Fraction(1, 4)),
        (True, (pi.mind_local_step(st_a, inp), bit), Fraction(3, 4)),
    )


def pi_leak_locus_instrument(
    action: str, state: tuple[EnactedCarrierPi, bool]
) -> tuple[SelectiveRow, ...]:
    pi, bit = state
    g = VertexGauge("s01", "e", "e", "e")
    inp = ReflInput("selfAudit") if action == "A" else ReflInput("eval", True, False)
    return (
        (False, (pi.regauge(g), bit), Fraction(1, 4)),
        (True, (pi.mind_local_step(bit, inp), bit), Fraction(3, 4)),
    )


def pi_leak_weight_instrument(
    action: str, state: tuple[EnactedCarrierPi, bool]
) -> tuple[SelectiveRow, ...]:
    pi, bit = state
    g = VertexGauge("s01", "e", "e", "e")
    w0 = Fraction(3, 4) if bit else Fraction(1, 4)
    w1 = Fraction(1, 4) if bit else Fraction(3, 4)
    return (
        (False, (pi.regauge(g), bit), w0),
        (True, (pi.mind_local_step(True, ReflInput("selfAudit")), bit), w1),
    )


def project_selective_trace(
    rows: tuple[SelectiveRow, ...],
) -> tuple[tuple[bool, EnactedCarrierPi, Fraction], ...]:
    return tuple((out, post_ub[0], w) for out, post_ub, w in rows)


def is_pi_full_trace_invariant(
    inst: SelectiveInstrument,
    actions: tuple[str, ...],
    carriers: tuple[EnactedCarrierPi, ...],
) -> bool:
    for act in actions:
        for pi in carriers:
            if project_selective_trace(inst(act, (pi, True))) != project_selective_trace(
                inst(act, (pi, False))
            ):
                return False
    return True


def run_adaptive_kraus_protocol(
    inst: SelectiveInstrument,
    depth: int,
    state: tuple[EnactedCarrierPi, bool],
    history: tuple[bool, ...] = (),
) -> dict[tuple[bool, ...], Fraction]:
    if depth <= 0:
        return {history: Fraction(1, 1)}
    action = "A" if (not history or history[-1]) else "B"
    totals: dict[tuple[bool, ...], Fraction] = {}
    for out, next_state, w in inst(action, state):
        sub = run_adaptive_kraus_protocol(
            inst, depth - 1, next_state, history + (out,)
        )
        for tr, sub_w in sub.items():
            totals[tr] = totals.get(tr, Fraction(0, 1)) + w * sub_w
    return totals


# ============================================================================
# 4. Deterministic Audit Summary & Swarm Custody Verification
# ============================================================================


def verify_m3_swarm_receipt(
    receipt_path: Path = _DEFAULT_SWARM_RECEIPT_PATH,
) -> dict[str, object]:
    if not receipt_path.is_file():
        raise ValueError(f"Missing M3 swarm receipt: {receipt_path}")
    raw = receipt_path.read_bytes()
    if b"\r" in raw:
        raise ValueError(f"CR byte detected in M3 swarm receipt: {receipt_path}")
    payload = json.loads(raw.decode("utf-8"))
    if not isinstance(payload, dict):
        raise ValueError("M3 swarm receipt root must be an object")
    if payload.get("AuthorityEffect") != "None":
        raise ValueError("M3 swarm receipt AuthorityEffect != 'None'")
    if payload.get("campaign") != "m3_unified_carrier_pi":
        raise ValueError("M3 swarm receipt campaign mismatch")
    if payload.get("overall_status") != "COMPLETED":
        raise ValueError(
            f"M3 swarm receipt overall_status={payload.get('overall_status')!r} != 'COMPLETED'"
        )
    pkt_count = payload.get("packet_count")
    ver_count = payload.get("verified_count")
    if (
        type(pkt_count) is not int
        or type(ver_count) is not int
        or pkt_count != 5
        or ver_count != 5
    ):
        raise ValueError(
            f"Expected 5/5 verified packets in M3 swarm receipt, got {ver_count}/{pkt_count}"
        )

    swarm_mod = _load_swarm_module()
    manifest_path = _REPO_ROOT / _M3_MANIFEST_RELPATH
    manifest_sha = swarm_mod.sha256_lf_str(manifest_path.read_text(encoding="utf-8"))
    if (
        payload.get("manifest_relpath") != _M3_MANIFEST_RELPATH
        or payload.get("manifest_sha256") != manifest_sha
    ):
        raise ValueError("M3 swarm receipt manifest binding mismatch")
    campaign, specs = swarm_mod.parse_manifest(manifest_path)
    packets = payload.get("packets")
    if (
        campaign != payload["campaign"]
        or not isinstance(packets, list)
        or len(packets) != 5
        or len(specs) != 5
        or len({spec.packet_id for spec in specs}) != 5
    ):
        raise ValueError("Expected five distinct M3 manifest and receipt packet rows")
    for spec, packet in zip(specs, packets, strict=True):
        binding = {
            "packet_id": spec.packet_id,
            "milestone": spec.milestone,
            "role": spec.role.value,
            "provider": spec.provider.value,
            "model": spec.model,
            "status": "VERIFIED",
        }
        if not isinstance(packet, dict) or any(
            packet.get(key) != value for key, value in binding.items()
        ):
            raise ValueError(f"M3 swarm receipt packet binding mismatch for {spec.packet_id}")
        attempts = packet.get("attempts")
        if not isinstance(attempts, list) or not attempts:
            raise ValueError(f"M3 swarm receipt missing attempts for {spec.packet_id}")
        for index, attempt in enumerate(attempts):
            if (
                not isinstance(attempt, dict)
                or type(attempt.get("attempt_index")) is not int
                or attempt["attempt_index"] != index
            ):
                raise ValueError(f"M3 swarm receipt invalid attempts for {spec.packet_id}")
        final = attempts[-1]
        verification = final.get("verification")
        if (
            type(packet.get("final_attempt_index")) is not int
            or packet["final_attempt_index"] != final["attempt_index"]
            or not isinstance(verification, dict)
            or verification.get("passed") is not True
            or any(
                packet.get(key) != final.get(key)
                for key in ("response_id", "prompt_sha256", "raw_output_sha256")
            )
        ):
            raise ValueError(f"M3 swarm receipt final attempt mismatch for {spec.packet_id}")

    _endpoints, guard = swarm_mod.resolve_env_endpoints(_REPO_ROOT)
    bundle_arg = _DEFAULT_M3_BUNDLE_PATH if _DEFAULT_M3_BUNDLE_PATH.is_file() else None
    ok, errs = swarm_mod.verify_swarm_receipt(
        receipt_path, _REPO_ROOT, guard, bundle_path=bundle_arg
    )
    if not ok:
        raise ValueError(
            f"M3 swarm receipt verification failed: {'; '.join(errs)}"
        )

    return {
        "receipt_sha256": sha256_hex(raw),
        "packet_count": int(pkt_count),
        "verified_packets": int(ver_count),
        "bundle_present": _DEFAULT_M3_BUNDLE_PATH.is_file(),
        "bundle_sha256": (
            sha256_hex(_DEFAULT_M3_BUNDLE_PATH.read_bytes())
            if _DEFAULT_M3_BUNDLE_PATH.is_file()
            else None
        ),
    }


def build_full_summary() -> dict[str, object]:
    all_gauges = [
        VertexGauge(g0, g1, g2, g3)
        for g0, g1, g2, g3 in product(ALL_S3_NAMES, repeat=4)
    ]
    two_vertex_gauges = [
        VertexGauge(g0, g1, g0, g1)
        for g0, g1 in product(ALL_S3_NAMES, repeat=2)
    ]
    if len(all_gauges) != 1296 or len(two_vertex_gauges) != 36:
        raise ValueError("Unexpected S3 gauge group enumeration size")

    for g in all_gauges:
        rf = PI_STAR_FLAT.regauge(g)
        rt = PI_STAR_TIDAL.regauge(g)
        if (
            rf.closed_loop_p_plus_num4() != 4
            or rt.closed_loop_p_plus_num4() != 2
            or project_qm(FULL_SHADOW_TERMS, rf) != project_qm(FULL_SHADOW_TERMS, PI_STAR_FLAT)
            or project_mind(FULL_SHADOW_TERMS, rf) != project_mind(FULL_SHADOW_TERMS, PI_STAR_FLAT)
            or project_sr(FULL_SHADOW_TERMS, rf) != project_sr(FULL_SHADOW_TERMS, PI_STAR_FLAT)
            or erase_carrier_connection(rf) != erase_carrier_connection(rt)
        ):
            raise ValueError("S3^4 regauging invariance failed on EnactedCarrierPi")

    mind_step_checks = 0
    for st_a in (False, True):
        for inp in ALL_REFL_INPUTS_12:
            stepped = PI_STAR_FLAT.mind_local_step(st_a, inp)
            if (
                project_qm(FULL_SHADOW_TERMS, stepped)
                != project_qm(FULL_SHADOW_TERMS, PI_STAR_FLAT)
                or project_sr(FULL_SHADOW_TERMS, stepped)
                != project_sr(FULL_SHADOW_TERMS, PI_STAR_FLAT)
                or project_gr(FULL_SHADOW_TERMS, stepped)
                != project_gr(FULL_SHADOW_TERMS, PI_STAR_FLAT)
            ):
                raise ValueError("Mind local step leaked into physical shadow view")
            mind_step_checks += 1

    dist_t = run_adaptive_kraus_protocol(
        pi_example_instrument, 3, (PI_STAR_FLAT, True)
    )
    dist_f = run_adaptive_kraus_protocol(
        pi_example_instrument, 3, (PI_STAR_FLAT, False)
    )
    if dist_t != dist_f or sum(dist_t.values(), Fraction(0, 1)) != Fraction(1, 1):
        raise ValueError("Adaptive selective Kraus trace equality failed")

    return {
        "claim_id": "UM-06A",
        "um_06_qualia_clause_status": "LEAN4_CHECKED",
        "lean_module": "experiments/ana_000_to_chalmers/lean4/ManyShadowsUnifiedCarrier.lean",
        "shared_core_carrier": "Chalmers.Core.EnactedCarrierPi",
        "qm_ghz_num8_flat": PI_STAR_FLAT.qm_ghz_quantum_num8.to_pair(),
        "qm_ghz_cap8_flat": PI_STAR_FLAT.qm_ghz_classical_cap8.to_pair(),
        "qm_strict_advantage_holds": PI_STAR_FLAT.qm_ghz_classical_cap8.lt(
            PI_STAR_FLAT.qm_ghz_quantum_num8
        ),
        "sr_proper_time_diff_flat": PI_STAR_FLAT.proper_time_diff(),
        "gr_flat_holonomy_and_4p_plus": [
            PI_STAR_FLAT.conn.holonomy(),
            PI_STAR_FLAT.closed_loop_p_plus_num4(),
        ],
        "gr_tidal_holonomy_and_4p_plus": [
            PI_STAR_TIDAL.conn.holonomy(),
            PI_STAR_TIDAL.closed_loop_p_plus_num4(),
        ],
        "gr_erased_connection_records_collide": (
            erase_carrier_connection(PI_STAR_FLAT)
            == erase_carrier_connection(PI_STAR_TIDAL)
        ),
        "mind_full_vs_bare_active_tag": [
            project_mind(FULL_SHADOW_TERMS, PI_STAR_FLAT).active_tag,
            project_mind(BARE_SHADOW_TERMS, PI_STAR_FLAT).active_tag,
        ],
        "s3_two_vertex_regaugings_verified": len(two_vertex_gauges),
        "s3_four_vertex_regaugings_verified": len(all_gauges),
        "mind_local_step_nosignaling_checks": mind_step_checks,
        "kraus_depth3_distinct_traces": len(dist_t),
        "kraus_depth3_total_mass": str(sum(dist_t.values(), Fraction(0, 1))),
        "preserved_open_boundaries": {
            "UM-06": "LEAN4_CHECKED",
            "SD-08A": "OPEN_BRIDGE",
            "SD-08C": "OPEN_BRIDGE",
            "SD-08D": "OPEN_BRIDGE",
            "CH-11": "OPEN_BRIDGE",
            "UM-07": "OPEN_BRIDGE",
            "OWE-10704": "OPEN",
            "OWE-51": "OPEN",
            "CH-01": "EMPIRICAL_HYPOTHESIS",
            "QP-03": "EMPIRICAL_HYPOTHESIS",
            "SD-04B": "EMPIRICAL_HYPOTHESIS",
            "GR-08": "EMPIRICAL_HYPOTHESIS",
        },
    }


# ============================================================================
# 5. Unit Test Suite (Generation vs. Receipt Replay Partition)
# ============================================================================

_RECEIPT_REPLAY_ONLY_TESTS: frozenset[str] = frozenset(
    {
        "test_receipt_binding_when_present",
        "test_write_receipt_custom_path_with_stale_default",
    }
)


class ManyShadowsUnifiedCarrierTests(unittest.TestCase):
    def test_00_zero_float_ast_hygiene(self) -> None:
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
            if isinstance(m, ast.FunctionDef) and m.name == "test_00_zero_float_ast_hygiene"
        ]
        for node in ast.walk(tree):
            lineno = node.lineno if hasattr(node, "lineno") else -1
            if any(lo <= lineno <= hi for lo, hi in gate_spans):
                continue
            if isinstance(node, ast.Constant):
                self.assertNotIn(type(node.value).__name__, ("fl" + "oat", "comp" + "lex"))
            if isinstance(node, ast.Name):
                self.assertNotIn(node.id, forbidden_ids)
            if isinstance(node, ast.Attribute):
                self.assertNotIn(node.attr, forbidden_ids)
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                rhs = node.right
                is_neg_int = (
                    isinstance(rhs, ast.Constant) and type(rhs.value) is int and rhs.value < 0
                ) or (
                    isinstance(rhs, ast.UnaryOp)
                    and isinstance(rhs.op, ast.USub)
                    and isinstance(rhs.operand, ast.Constant)
                    and type(rhs.operand.value) is int
                )
                self.assertFalse(is_neg_int, f"Forbidden negative-int power at line {node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                for side in (node.left, node.right):
                    cur = side
                    while isinstance(cur, ast.UnaryOp) and isinstance(cur.op, (ast.UAdd, ast.USub)):
                        cur = cur.operand
                    self.assertFalse(
                        isinstance(cur, ast.Constant) and type(cur.value) is int,
                        f"Forbidden true-division with int literal at line {node.lineno}",
                    )

    def test_01_concrete_four_shadow_inhabitation_and_obstruction_schema(self) -> None:
        """Verify simultaneous 4-shadow inhabitation, m_refl_step transitions, and stripped-term obstructions on finite samples."""
        self.assertEqual(C_ONE.norm_sq(), Q2_ONE)
        self.assertEqual(C_IMAG.norm_sq(), Q2_ONE)
        self.assertEqual(C_ONE.to_quad(), [1, 0, 0, 0])
        self.assertFalse(LorentzLeg(5, 0, -5).valid_timelike())
        self.assertFalse(LorentzLeg(-5, 0, -5).valid_timelike())
        self.assertFalse(LorentzLeg(0, 0, 0).valid_timelike())

        # Exact m_refl_step ReflState9 transition assertions across all 4 ReflInput kinds (kills PY2-01)
        st0 = ReflState9("inverted", "direct")
        self.assertEqual(m_refl_step(st0, ReflInput("eval", False, False, "direct")), st0)
        self.assertEqual(m_refl_step(st0, ReflInput("warrant", False, True, "direct")), ReflState9("inverted", "inverted"))
        self.assertEqual(m_refl_step(st0, ReflInput("warrant", True, True, "direct")), ReflState9("direct", "direct"))
        self.assertEqual(m_refl_step(st0, ReflInput("warrant", True, False, "direct")), st0)
        self.assertEqual(m_refl_step(st0, ReflInput("perturb", False, False, "faultZ")), ReflState9("faultZ", "direct"))
        self.assertEqual(m_refl_step(st0, ReflInput("selfAudit", False, False, "direct")), ReflState9("inverted", "inverted"))
        self.assertEqual(
            PI_STAR_FLAT.mind_local_step(False, ReflInput("selfAudit", False, False, "direct")).refl_state.self_tag,
            "faultZ",
        )
        self.assertTrue(
            PI_STAR_FLAT.qm_ghz_classical_cap8.lt(PI_STAR_FLAT.qm_ghz_quantum_num8)
        )
        self.assertFalse(
            PI_STAR_FLAT.qm_ghz_quantum_num8.lt(PI_STAR_FLAT.qm_ghz_classical_cap8)
        )
        for leg in (
            PI_STAR_FLAT.split_leg,
            PI_STAR_FLAT.upper_travel_leg,
            PI_STAR_FLAT.hold_leg,
            PI_STAR_FLAT.lower_recomb_leg,
        ):
            self.assertTrue(leg.valid_timelike())
        self.assertEqual(
            project_sr(FULL_SHADOW_TERMS, PI_STAR_FLAT).proper_time_diff, -16
        )
        self.assertEqual(
            project_gr(FULL_SHADOW_TERMS, PI_STAR_FLAT).assigned_holonomy, "e"
        )
        self.assertEqual(
            project_gr(FULL_SHADOW_TERMS, PI_STAR_FLAT).detector_p_plus_num4, 4
        )
        self.assertEqual(
            project_gr(FULL_SHADOW_TERMS, PI_STAR_TIDAL).assigned_holonomy, "c021"
        )
        self.assertEqual(
            project_gr(FULL_SHADOW_TERMS, PI_STAR_TIDAL).detector_p_plus_num4, 2
        )
        self.assertEqual(
            project_mind(FULL_SHADOW_TERMS, PI_STAR_FLAT).active_tag, "faultZ"
        )
        self.assertEqual(
            project_mind(BARE_SHADOW_TERMS, PI_STAR_FLAT).active_tag, "direct"
        )

        # Shared LocalGlobalObstructionSchema witness pairs across all 4 shadows
        self.assertEqual(
            project_qm(QM_STRIPPED_TERMS, PI_STAR_FLAT),
            project_qm(QM_STRIPPED_TERMS, QM_WITNESS_B),
        )
        self.assertNotEqual(
            project_qm(FULL_SHADOW_TERMS, PI_STAR_FLAT).active_win_num8,
            project_qm(FULL_SHADOW_TERMS, QM_WITNESS_B).active_win_num8,
        )

        self.assertEqual(
            project_sr(SR_STRIPPED_TERMS, PI_STAR_FLAT),
            project_sr(SR_STRIPPED_TERMS, SR_WITNESS_B),
        )
        self.assertNotEqual(
            project_sr(FULL_SHADOW_TERMS, PI_STAR_FLAT).proper_time_diff,
            project_sr(FULL_SHADOW_TERMS, SR_WITNESS_B).proper_time_diff,
        )

        self.assertEqual(
            project_gr(GR_STRIPPED_TERMS, PI_STAR_FLAT),
            project_gr(GR_STRIPPED_TERMS, PI_STAR_TIDAL),
        )
        self.assertNotEqual(
            project_gr(FULL_SHADOW_TERMS, PI_STAR_FLAT).detector_p_plus_num4,
            project_gr(FULL_SHADOW_TERMS, PI_STAR_TIDAL).detector_p_plus_num4,
        )

        self.assertEqual(
            project_mind(MIND_STRIPPED_TERMS, PI_STAR_FLAT),
            project_mind(MIND_STRIPPED_TERMS, MIND_WITNESS_B),
        )
        self.assertNotEqual(
            project_mind(FULL_SHADOW_TERMS, PI_STAR_FLAT).active_tag,
            project_mind(FULL_SHADOW_TERMS, MIND_WITNESS_B).active_tag,
        )

    def test_02_mind_locus_writes_zero_spacelike_qm_signaling_and_causal_swaps(
        self,
    ) -> None:
        """Verify 0 spacelike signaling into QM reduced marginals and exact swap commutation."""
        # Unnormalized Bell density matrix 2 * |Phi+><Phi+| over QSqrt2I on (A, B)
        # where |Phi+> = (|00> + |11>) / sqrt(2), so 2 * rho_AB has entries 1 at corners (0,0), (0,3), (3,0), (3,3)
        rho_bell_2: QMat = (
            (C_ONE, C_ZERO, C_ZERO, C_ONE),
            (C_ZERO, C_ZERO, C_ZERO, C_ZERO),
            (C_ZERO, C_ZERO, C_ZERO, C_ZERO),
            (C_ONE, C_ZERO, C_ZERO, C_ONE),
        )
        id_2: QMat = ((C_ONE, C_ZERO), (C_ZERO, C_ONE))
        pauli_x_2: QMat = ((C_ZERO, C_ONE), (C_ONE, C_ZERO))
        pauli_z_2: QMat = ((C_ONE, C_ZERO), (C_ZERO, C_NEG_ONE))
        phase_s_2: QMat = ((C_ONE, C_ZERO), (C_ZERO, C_IMAG))
        # Scaled Hadamard sqrt(2) * H over QSqrt2I (norm factor 2)
        h_scaled_2: QMat = (
            (QSqrt2I(Q2_ONE, Q2_ZERO), QSqrt2I(Q2_ONE, Q2_ZERO)),
            (QSqrt2I(Q2_ONE, Q2_ZERO), QSqrt2I(Q2_ONE.neg(), Q2_ZERO)),
        )

        baseline_b_2 = partial_trace_locus_a_4x4(rho_bell_2)
        self.assertEqual(baseline_b_2, ((C_ONE, C_ZERO), (C_ZERO, C_ONE)))

        for u_a in (id_2, pauli_x_2, pauli_z_2, phase_s_2):
            op_ab = qmat_kron(u_a, id_2)
            evolved = qmat_mul(qmat_mul(op_ab, rho_bell_2), qmat_dag(op_ab))
            self.assertEqual(partial_trace_locus_a_4x4(evolved), baseline_b_2)

        # Projective measurement channel {P0, P1} on locus A (unnormalized sum P0 rho P0 + P1 rho P1)
        p0_a = qmat_kron(((C_ONE, C_ZERO), (C_ZERO, C_ZERO)), id_2)
        p1_a = qmat_kron(((C_ZERO, C_ZERO), (C_ZERO, C_ONE)), id_2)
        post_meas_ab = tuple(
            tuple(
                qmat_mul(qmat_mul(p0_a, rho_bell_2), p0_a)[r][c].add(
                    qmat_mul(qmat_mul(p1_a, rho_bell_2), p1_a)[r][c]
                )
                for c in range(4)
            )
            for r in range(4)
        )
        self.assertEqual(partial_trace_locus_a_4x4(post_meas_ab), baseline_b_2)

        # Scaled Hadamard check: (sqrt(2) H)_A (2 rho) (sqrt(2) H)_A^dag = 2 * (2 rho') => Tr_A = 2 * baseline_b_2
        op_h_ab = qmat_kron(h_scaled_2, id_2)
        evolved_h = qmat_mul(qmat_mul(op_h_ab, rho_bell_2), qmat_dag(op_h_ab))
        tr_b_h = partial_trace_locus_a_4x4(evolved_h)
        self.assertEqual(
            tr_b_h,
            (
                (QSqrt2I(Q2_TWO, Q2_ZERO), C_ZERO),
                (C_ZERO, QSqrt2I(Q2_TWO, Q2_ZERO)),
            ),
        )

        # Carrier-level no-signaling and disjoint causal-swap commutation across all inputs
        sample_gauges = (
            VertexGauge("e", "e", "e", "e"),
            VertexGauge("s01", "s12", "c012", "c021"),
            VertexGauge("c021", "s02", "s01", "s12"),
        )
        for terms in (FULL_SHADOW_TERMS, BARE_SHADOW_TERMS, QM_STRIPPED_TERMS):
            for pi in (PI_STAR_FLAT, PI_STAR_TIDAL):
                for st_a in (False, True):
                    for st_b in (False, True):
                        for inp in ALL_REFL_INPUTS_12:
                            s_mind = pi.mind_local_step(st_a, inp)
                            self.assertEqual(project_qm(terms, s_mind), project_qm(terms, pi))
                            self.assertEqual(
                                project_qm(terms, s_mind).locus_b_marginal,
                                project_qm(terms, pi).locus_b_marginal,
                            )
                            self.assertEqual(project_sr(terms, s_mind), project_sr(terms, pi))
                            self.assertEqual(project_gr(terms, s_mind), project_gr(terms, pi))
                            self.assertEqual(
                                s_mind.locus_b_step(st_b),
                                pi.locus_b_step(st_b).mind_local_step(st_a, inp),
                            )
                            for g in sample_gauges:
                                self.assertEqual(
                                    s_mind.regauge(g),
                                    pi.regauge(g).mind_local_step(st_a, inp),
                                )
                                self.assertEqual(
                                    pi.locus_b_step(st_b).regauge(g),
                                    pi.regauge(g).locus_b_step(st_b),
                                )

    def test_03_exhaustive_1296_s3_4_regauging_invariance(self) -> None:
        """Exhaustively check all 6^4 = 1,296 S3^4 vertex regaugings across all 6 PiShadowTerms profiles."""
        all_profiles = (
            FULL_SHADOW_TERMS,
            BARE_SHADOW_TERMS,
            QM_STRIPPED_TERMS,
            SR_STRIPPED_TERMS,
            GR_STRIPPED_TERMS,
            MIND_STRIPPED_TERMS,
        )
        count = 0
        for g0, g1, g2, g3 in product(ALL_S3_NAMES, repeat=4):
            g = VertexGauge(g0, g1, g2, g3)
            flat_g = PI_STAR_FLAT.regauge(g)
            tidal_g = PI_STAR_TIDAL.regauge(g)
            self.assertEqual(flat_g.closed_loop_p_plus_num4(), 4)
            self.assertEqual(tidal_g.closed_loop_p_plus_num4(), 2)
            for terms in all_profiles:
                self.assertEqual(
                    project_qm(terms, flat_g), project_qm(terms, PI_STAR_FLAT)
                )
                self.assertEqual(
                    project_mind(terms, flat_g), project_mind(terms, PI_STAR_FLAT)
                )
                self.assertEqual(
                    project_sr(terms, flat_g), project_sr(terms, PI_STAR_FLAT)
                )
                self.assertEqual(
                    project_qm(terms, tidal_g), project_qm(terms, PI_STAR_TIDAL)
                )
                self.assertEqual(
                    project_mind(terms, tidal_g), project_mind(terms, PI_STAR_TIDAL)
                )
            count += 1
        self.assertEqual(count, 1296)

    def test_04_n2_all_four_shadow_term_erasure_non_recovery(self) -> None:
        """Verify all 4 surgical N2 PiShadowTerms drops and bareShadowTerms non-recovery."""
        # 1. Drop QM phase terms -> classical cap <= 6, phase erased, collision on QM_WITNESS_B
        qm_drop_flat = project_qm(QM_STRIPPED_TERMS, PI_STAR_FLAT)
        qm_drop_b = project_qm(QM_STRIPPED_TERMS, QM_WITNESS_B)
        self.assertEqual(qm_drop_flat, qm_drop_b)
        self.assertEqual(qm_drop_flat.active_win_num8, QSqrt2(6, 0))
        self.assertTrue(qm_drop_flat.active_win_num8.le(QSqrt2(6, 0)))
        self.assertIsNone(qm_drop_flat.recomb_phase)
        self.assertNotEqual(
            PI_STAR_FLAT.qm_ghz_quantum_num8, QM_WITNESS_B.qm_ghz_quantum_num8
        )

        # 2. Drop SR causal terms -> properTimeDiff erased, collision on SR_WITNESS_B
        sr_drop_flat = project_sr(SR_STRIPPED_TERMS, PI_STAR_FLAT)
        sr_drop_b = project_sr(SR_STRIPPED_TERMS, SR_WITNESS_B)
        self.assertEqual(sr_drop_flat, sr_drop_b)
        self.assertIsNone(sr_drop_flat.proper_time_diff)
        self.assertEqual(PI_STAR_FLAT.proper_time_diff(), -16)
        self.assertEqual(SR_WITNESS_B.proper_time_diff(), -8)
        self.assertTrue(PI_STAR_FLAT.hold_leg.valid_timelike())
        self.assertFalse(SR_WITNESS_B.hold_leg.valid_timelike())
        for pi in (PI_STAR_FLAT, SR_WITNESS_B):
            self.assertIsNone(project_gr(BARE_SHADOW_TERMS, pi).erased_loop)
            self.assertIsNone(project_gr(BARE_SHADOW_TERMS, pi).assigned_holonomy)
            self.assertIsNone(project_gr(BARE_SHADOW_TERMS, pi).detector_p_plus_num4)
            legs = project_gr(GR_STRIPPED_TERMS, pi).erased_loop
            self.assertIsNotNone(legs)
            assert legs is not None
            recovered = (
                legs.split_leg.dtau + legs.upper_travel_leg.dtau
                - legs.hold_leg.dtau - legs.lower_recomb_leg.dtau
            )
            self.assertEqual(recovered, pi.proper_time_diff())

        # 3. Erase GR connection -> identical ErasedConnectionLoopRecord & GRShadowView,
        # while holonomy (.e vs .c021) and 4*p_+ (4 vs 2) differ (keeping SD-08D OPEN_BRIDGE)
        self.assertEqual(
            erase_carrier_connection(PI_STAR_FLAT),
            erase_carrier_connection(PI_STAR_TIDAL),
        )
        gr_drop_flat = project_gr(GR_STRIPPED_TERMS, PI_STAR_FLAT)
        gr_drop_tidal = project_gr(GR_STRIPPED_TERMS, PI_STAR_TIDAL)
        self.assertEqual(gr_drop_flat, gr_drop_tidal)
        self.assertIsNone(gr_drop_flat.assigned_holonomy)
        self.assertIsNone(gr_drop_flat.detector_p_plus_num4)
        self.assertEqual(PI_STAR_FLAT.conn.holonomy(), "e")
        self.assertEqual(PI_STAR_TIDAL.conn.holonomy(), "c021")
        self.assertEqual(PI_STAR_FLAT.closed_loop_p_plus_num4(), 4)
        self.assertEqual(PI_STAR_TIDAL.closed_loop_p_plus_num4(), 2)

        # 4. Drop Mind locus terms -> announcedCmd copier ('direct'), locusAStamp & carriedTouch erased
        mind_drop_flat = project_mind(MIND_STRIPPED_TERMS, PI_STAR_FLAT)
        mind_drop_b = project_mind(MIND_STRIPPED_TERMS, MIND_WITNESS_B)
        self.assertEqual(mind_drop_flat, mind_drop_b)
        self.assertEqual(mind_drop_flat.active_tag, "direct")
        self.assertIsNone(mind_drop_flat.locus_a_stamp)
        self.assertIsNone(mind_drop_flat.carried_touch)
        self.assertNotEqual(PI_STAR_FLAT.locus_a_stamp, MIND_WITNESS_B.locus_a_stamp)
        self.assertNotEqual(PI_STAR_FLAT.carried_touch, MIND_WITNESS_B.carried_touch)
        self.assertNotEqual(PI_STAR_FLAT.refl_state.rho, MIND_WITNESS_B.refl_state.rho)

        # 5. Simultaneous bareShadowTerms non-recovery across all 4 shadows
        self.assertEqual(
            project_qm(BARE_SHADOW_TERMS, PI_STAR_FLAT),
            project_qm(BARE_SHADOW_TERMS, QM_WITNESS_B),
        )
        self.assertEqual(
            project_sr(BARE_SHADOW_TERMS, PI_STAR_FLAT),
            project_sr(BARE_SHADOW_TERMS, SR_WITNESS_B),
        )
        self.assertEqual(
            project_gr(BARE_SHADOW_TERMS, PI_STAR_FLAT),
            project_gr(BARE_SHADOW_TERMS, PI_STAR_TIDAL),
        )
        self.assertEqual(
            project_mind(BARE_SHADOW_TERMS, PI_STAR_FLAT),
            project_mind(BARE_SHADOW_TERMS, MIND_WITNESS_B),
        )

    def test_05_selective_kraus_pi_times_bool_multi_step_trace_invariance(self) -> None:
        """Verify multi-step adaptive Kraus trace invariance and full-state factorization iff."""
        actions = ("A", "B")
        carriers = (PI_STAR_FLAT, PI_STAR_TIDAL, MIND_WITNESS_B)
        self.assertTrue(
            is_pi_full_trace_invariant(pi_example_instrument, actions, carriers)
        )
        for depth in range(5):
            for base_pi in carriers:
                d_true = run_adaptive_kraus_protocol(
                    pi_example_instrument, depth, (base_pi, True)
                )
                d_false = run_adaptive_kraus_protocol(
                    pi_example_instrument, depth, (base_pi, False)
                )
                self.assertEqual(d_true, d_false)
                self.assertEqual(
                    sum(d_true.values(), Fraction(0, 1)), Fraction(1, 1)
                )
                self.assertEqual(len(d_true), 1 << depth)

        # Leak locus control: outcome-only distributions match at depth 1..3, but full post-state trace diverges!
        for depth in range(1, 4):
            d_leak_t = run_adaptive_kraus_protocol(
                pi_leak_locus_instrument, depth, (PI_STAR_FLAT, True)
            )
            d_leak_f = run_adaptive_kraus_protocol(
                pi_leak_locus_instrument, depth, (PI_STAR_FLAT, False)
            )
            self.assertEqual(d_leak_t, d_leak_f)
        self.assertFalse(
            is_pi_full_trace_invariant(pi_leak_locus_instrument, actions, carriers)
        )

        # Leak weight control: diverges already on depth-1 outcome weights
        d_wt_t = run_adaptive_kraus_protocol(
            pi_leak_weight_instrument, 1, (PI_STAR_FLAT, True)
        )
        d_wt_f = run_adaptive_kraus_protocol(
            pi_leak_weight_instrument, 1, (PI_STAR_FLAT, False)
        )
        self.assertNotEqual(d_wt_t, d_wt_f)
        self.assertFalse(
            is_pi_full_trace_invariant(pi_leak_weight_instrument, actions, carriers)
        )

        # Action-sensitive Kraus instrument ("A" vs "B" distinct weights) and "B"-only leak control (kills PY2-03)
        def pi_action_sensitive_instrument(
            action: str, ub: tuple[EnactedCarrierPi, bool]
        ) -> tuple[SelectiveRow, ...]:
            pi, b = ub
            if action == "A":
                return (
                    (False, (pi, b), Fraction(1, 4)),
                    (True, (pi, not b), Fraction(3, 4)),
                )
            return (
                (False, (pi, not b), Fraction(1, 3)),
                (True, (pi, b), Fraction(2, 3)),
            )

        def pi_b_only_leak_instrument(
            action: str, ub: tuple[EnactedCarrierPi, bool]
        ) -> tuple[SelectiveRow, ...]:
            pi, b = ub
            if action == "A":
                return (
                    (False, (pi, b), Fraction(1, 2)),
                    (True, (pi, b), Fraction(1, 2)),
                )
            return (
                (False, (pi, b), Fraction(3, 4) if b else Fraction(1, 4)),
                (True, (pi, b), Fraction(1, 4) if b else Fraction(3, 4)),
            )

        self.assertTrue(
            is_pi_full_trace_invariant(pi_action_sensitive_instrument, actions, carriers)
        )
        d_as_t = run_adaptive_kraus_protocol(
            pi_action_sensitive_instrument, 2, (PI_STAR_FLAT, True)
        )
        d_as_f = run_adaptive_kraus_protocol(
            pi_action_sensitive_instrument, 2, (PI_STAR_FLAT, False)
        )
        self.assertEqual(d_as_t, d_as_f)
        self.assertEqual(d_as_t[(False, True)], Fraction(1, 4) * Fraction(2, 3))
        self.assertFalse(
            is_pi_full_trace_invariant(pi_b_only_leak_instrument, actions, carriers)
        )

    def test_06_m3_swarm_receipt_and_bundle_custody(self) -> None:
        """Verify offline custody and 5/5 VERIFIED packet status of M3 swarm receipt."""
        info = verify_m3_swarm_receipt()
        self.assertEqual(info["packet_count"], 5)
        self.assertEqual(info["verified_packets"], 5)
        self.assertIsInstance(info["receipt_sha256"], str)
        self.assertEqual(len(str(info["receipt_sha256"])), 64)

        original = _DEFAULT_SWARM_RECEIPT_PATH.read_bytes()
        with tempfile.TemporaryDirectory() as scratch:
            receipt = Path(scratch) / "m3_swarm_receipt.json"
            for mutation, error in (
                ("missing", "five distinct"),
                ("duplicate", "packet binding mismatch"),
                ("failed", "final attempt mismatch"),
                ("unbound", "manifest binding mismatch"),
            ):
                with self.subTest(mutation=mutation):
                    payload = json.loads(original)
                    packets = payload["packets"]
                    if mutation == "missing":
                        packets.pop()
                    elif mutation == "duplicate":
                        packets[-1] = packets[0]
                    elif mutation == "failed":
                        packets[-1]["attempts"][-1]["verification"]["passed"] = False
                    else:
                        del payload["manifest_sha256"]
                    receipt.write_text(json.dumps(payload), encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, error):
                        verify_m3_swarm_receipt(receipt)

    def test_semantic_mutants_rejected(self) -> None:
        """Verify 5 hostile semantic mutations across QM, GR, N2, and Kraus lifts are rejected."""
        # Mutant 1: Mind locus-write leaking new_stamp_a into qm_locus_b_marginal (spacelike signaling)
        def signaling_mind_step(
            pi: EnactedCarrierPi, new_stamp_a: bool, inp: ReflInput
        ) -> EnactedCarrierPi:
            leaked_b = C_ONE if new_stamp_a else C_ZERO
            return replace(
                pi.mind_local_step(new_stamp_a, inp),
                qm_locus_b_marginal=leaked_b,
            )

        sig_false = signaling_mind_step(PI_STAR_FLAT, False, ReflInput("selfAudit"))
        sig_true = signaling_mind_step(PI_STAR_FLAT, True, ReflInput("selfAudit"))
        self.assertNotEqual(
            project_qm(FULL_SHADOW_TERMS, sig_false).locus_b_marginal,
            project_qm(FULL_SHADOW_TERMS, sig_true).locus_b_marginal,
        )

        # Mutant 2: Broken one-sided regauge on u_split fails p_+ gauge invariance
        g_bad = VertexGauge("e", "s01", "e", "e")
        broken_conn = PlaquetteConnection(
            u_split=mul_s3(g_bad.g1, PI_STAR_FLAT.conn.u_split),
            u_upper=PI_STAR_FLAT.conn.u_upper,
            u_hold=PI_STAR_FLAT.conn.u_hold,
            u_lower=PI_STAR_FLAT.conn.u_lower,
        )
        broken_pi = replace(
            PI_STAR_FLAT,
            conn=broken_conn,
            base_qutrit=eval_s3(g_bad.g0, PI_STAR_FLAT.base_qutrit),
        )
        self.assertNotEqual(
            broken_pi.closed_loop_p_plus_num4(),
            PI_STAR_FLAT.closed_loop_p_plus_num4(),
        )

        # Mutant 3: Terms-bypassing QM projection leaking quantum GHZ numerator under qm_phase_terms=False
        def leaky_project_qm(terms: PiShadowTerms, pi: EnactedCarrierPi) -> QMShadowView:
            return QMShadowView(
                active_win_num8=pi.qm_ghz_quantum_num8,
                locus_b_marginal=pi.qm_locus_b_marginal,
                recomb_phase=pi.recomb_phase if terms.qm_phase_terms else None,
            )

        self.assertFalse(
            leaky_project_qm(QM_STRIPPED_TERMS, PI_STAR_FLAT).active_win_num8.le(
                QSqrt2(6, 0)
            )
        )

        # Mutant 4: Non-erasing connection record retaining holonomy distinguishes flat vs tidal
        non_erased_flat = (erase_carrier_connection(PI_STAR_FLAT), PI_STAR_FLAT.conn.holonomy())
        non_erased_tidal = (
            erase_carrier_connection(PI_STAR_TIDAL),
            PI_STAR_TIDAL.conn.holonomy(),
        )
        self.assertNotEqual(non_erased_flat, non_erased_tidal)

        # Mutant 5: Bool-coupled Kraus instruments rejected by full selective trace check
        self.assertFalse(
            is_pi_full_trace_invariant(
                pi_leak_locus_instrument, ("A", "B"), (PI_STAR_FLAT,)
            )
        )
        self.assertFalse(
            is_pi_full_trace_invariant(
                pi_leak_weight_instrument, ("A", "B"), (PI_STAR_FLAT,)
            )
        )

    def test_receipt_binding_when_present(self) -> None:
        verify_receipt_file(_DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_with_stale_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_root = Path(tmp_dir)
            custom_out = tmp_root / "custom_m3_receipt.json"
            written = write_receipt(custom_out, verbosity=0)
            self.assertEqual(written["status"], "PASS")
            self.assertEqual(written["generation_tests_run"], 8)
            self.assertEqual(written["generation_tests_passed"], 8)
            verify_receipt_file(custom_out)
            self.assertNotIn(b"\r", custom_out.read_bytes())


def _discover_test_partition() -> tuple[list[str], list[str], list[str]]:
    all_names = sorted(
        name
        for name in dir(ManyShadowsUnifiedCarrierTests)
        if name.startswith("test_")
    )
    if not _RECEIPT_REPLAY_ONLY_TESTS.issubset(all_names):
        raise RuntimeError("Declared replay-only receipt tests missing from test case")
    gen_names = [n for n in all_names if n not in _RECEIPT_REPLAY_ONLY_TESTS]
    replay_names = [n for n in all_names if n in _RECEIPT_REPLAY_ONLY_TESTS]
    return all_names, gen_names, replay_names


def _has_raw_host_path(cmd: str, repo_root: Path) -> bool:
    if str(repo_root) in cmd or repo_root.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def verify_receipt_file(receipt_path: Path) -> dict[str, object]:
    if not receipt_path.is_file():
        raise ValueError(f"Missing M3 unified carrier receipt: {receipt_path}")
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR byte detected in {receipt_path}")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if (
        payload.get("AuthorityEffect") != "None"
        or payload.get("schema")
        != "omega_codex.chalmers.many_shadows_unified_carrier.v1"
        or payload.get("status") != "PASS"
        or payload.get("arithmetic_domain")
        != "exact_int_bool_fraction_qsqrt2_qsqrt2i_only"
        or payload.get("zero_float_ast_verified") is not True
    ):
        raise ValueError(f"Receipt {receipt_path} header/status invalid")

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
    if payload.get("source_sha256") != sha256_hex(_HERE.read_bytes()):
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

    return payload


def write_receipt(out_path: Path, verbosity: int = 0) -> dict[str, object]:
    rel_src = _HERE.relative_to(_REPO_ROOT).as_posix()
    all_names, gen_names, replay_names = _discover_test_partition()

    suite = unittest.TestSuite(
        ManyShadowsUnifiedCarrierTests(name) for name in gen_names
    )
    runner_buf = io.StringIO()
    result = unittest.TextTestRunner(stream=runner_buf, verbosity=verbosity).run(suite)
    if verbosity >= 2:
        sys.stderr.write(runner_buf.getvalue())
    if not result.wasSuccessful() or result.testsRun != len(gen_names):
        raise RuntimeError(
            f"Generation test suite failed:\n{runner_buf.getvalue()}"
        )
    if len(result.skipped) != 0:
        raise RuntimeError("Unexpected skipped tests during receipt generation")

    gen_passed = result.testsRun - len(result.failures) - len(result.errors)
    try:
        rel_out = out_path.resolve().relative_to(_REPO_ROOT).as_posix()
    except ValueError:
        rel_out = "<custom_path>"

    receipt: dict[str, object] = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.many_shadows_unified_carrier.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "generation_command": f"py -3.12 {rel_src} --write-receipt {rel_out}",
        "command": f"py -3.12 {rel_src} -v",
        "python_version": platform.python_version(),
        "arithmetic_domain": "exact_int_bool_fraction_qsqrt2_qsqrt2i_only",
        "zero_float_ast_verified": True,
        "source_path": rel_src,
        "source_sha256": sha256_hex(_HERE.read_bytes()),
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
    if any(
        arg == "--write-receipt" or arg.startswith("--write-receipt=") for arg in args
    ):
        write_parser = argparse.ArgumentParser(
            prog="many_shadows_unified_carrier.py",
            description="Generate and bind-verify Slice M3 unified carrier receipt.",
        )
        write_parser.add_argument(
            "--write-receipt",
            dest="write_receipt",
            nargs="?",
            const=str(_DEFAULT_RECEIPT_PATH),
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

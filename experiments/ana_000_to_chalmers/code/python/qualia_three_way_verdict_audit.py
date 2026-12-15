#!/usr/bin/env python3
"""Exact zero-floating-point verifier for QualiaThreeWayVerdict (CH-12, UM-09, UM-06):
Fork A 4-gate characterization & N=4 gradual-replacement noticing chains,
Fork B Russellian non-product bundle & exhaustive Fin 4 -> Fin 2 projectable
transition enumerator, AB-PHEN-08 acquaintance-vs-Terms equivalence, Fork C
three-way exhaustion & per-fiber FiniteFiberBivalence across 1,554 finite base
models (n = 1..4), PR #547 review regressions, and M4 swarm receipt / bundle custody.

Standard library only; exact int, bool, and fractions.Fraction arithmetic.
Zero non-exact numeric AST nodes.

Run full suite (generation + receipt replay):
    py -3.12 experiments/ana_000_to_chalmers/code/python/qualia_three_way_verdict_audit.py -v
Emit receipt:
    py -3.12 experiments/ana_000_to_chalmers/code/python/qualia_three_way_verdict_audit.py --write-receipt experiments/ana_000_to_chalmers/evidence/qualia_three_way_verdict_receipt.json
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import importlib.util
import io
from itertools import permutations, product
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
    _CHALMERS_ROOT / "evidence" / "qualia_three_way_verdict_receipt.json"
)
_DEFAULT_SWARM_RECEIPT_PATH = (
    _CHALMERS_ROOT / "evidence" / "m4_dark_copy_fork_swarm_receipt.json"
)
_M4_MANIFEST_RELPATH = "experiments/ana_000_to_chalmers/manifests/m4_dark_copy_fork_manifest.json"
_DEFAULT_M4_BUNDLE_PATH = (
    _CHALMERS_ROOT / "evidence" / "m4_swarm_runs_bundle.tar.gz"
)

_RECEIPT_REPLAY_ONLY_TESTS = frozenset(
    {
        "test_receipt_binding_when_present",
        "test_write_receipt_custom_path_with_stale_default",
    }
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
# 1. Shared Carriers Mirroring `Chalmers.Core` & `QualiaThreeWayVerdict`
# ============================================================================


@dataclass(frozen=True)
class CarrierSample:
    name: str
    occ_left: int
    occ_right: int
    carried_touch: bool
    refl_rho: str
    qm_win_num8: tuple[int, int]
    proper_time_diff: int
    holonomy: str

    def is_enacted_reflective(self) -> bool:
        return (self.occ_left != self.occ_right) and self.carried_touch

    def public_trace(self) -> tuple[tuple[int, int], int, str, str]:
        return (
            self.qm_win_num8,
            self.proper_time_diff,
            self.holonomy,
            self.refl_rho,
        )


PI_STAR_FLAT = CarrierSample(
    name="piStarFlat",
    occ_left=0,
    occ_right=1,
    carried_touch=True,
    refl_rho="faultZ",
    qm_win_num8=(5, 1),
    proper_time_diff=-16,
    holonomy="e",
)

PI_STAR_TIDAL = CarrierSample(
    name="piStarTidal",
    occ_left=0,
    occ_right=1,
    carried_touch=True,
    refl_rho="faultZ",
    qm_win_num8=(5, 1),
    proper_time_diff=-16,
    holonomy="c021",
)

COMPARATOR_PI_FLAT = CarrierSample(
    name="comparatorPiFlat",
    occ_left=0,
    occ_right=0,
    carried_touch=False,
    refl_rho="direct",
    qm_win_num8=(5, 1),
    proper_time_diff=-16,
    holonomy="e",
)

SAMPLE_CARRIERS: tuple[CarrierSample, ...] = (
    PI_STAR_FLAT,
    PI_STAR_TIDAL,
    COMPARATOR_PI_FLAT,
)


@dataclass(frozen=True)
class FirstPersonEncounterTerms:
    sealed_account_confirmed: bool
    excludes_two_state_comparator: bool
    all_null_excluded: bool

    def closes_stalk(self, pi: CarrierSample) -> bool:
        return (
            self.sealed_account_confirmed
            and self.excludes_two_state_comparator
            and self.all_null_excluded
            and pi.is_enacted_reflective()
        )


CLOSED_ENCOUNTER_TERMS = FirstPersonEncounterTerms(True, True, True)
PUBLIC_ONLY_ENCOUNTER_TERMS = FirstPersonEncounterTerms(False, True, True)


@dataclass(frozen=True)
class ConstitutiveBridgeCandidate:
    name: str
    v_universe: tuple[str, ...]
    null_set: frozenset[str]
    r_fn: Callable[[CarrierSample, bool], object]
    s_fn: Callable[[str], object]
    antecedent_fn: Callable[[CarrierSample, bool], bool]
    bridge_premise_supplied: bool

    def compatible_null_lift(self, pi: CarrierSample, b: bool) -> bool:
        rv = self.r_fn(pi, b)
        return any(v in self.null_set and rv == self.s_fn(v) for v in self.v_universe)

    def publicly_grounded(self) -> bool:
        return all(
            self.r_fn(pi, True) == self.r_fn(pi, False)
            and self.antecedent_fn(pi, True) == self.antecedent_fn(pi, False)
            for pi in SAMPLE_CARRIERS
        )

    def non_circular_terms(self) -> bool:
        if not self.bridge_premise_supplied:
            return self.publicly_grounded()
        return True

    def excludes_two_state_comparator(self) -> bool:
        for pi in SAMPLE_CARRIERS:
            if not pi.is_enacted_reflective():
                if self.antecedent_fn(pi, True) or self.antecedent_fn(pi, False):
                    return False
                if not self.compatible_null_lift(pi, True):
                    return False
        return True

    def survives_nt_bijection(self) -> bool:
        non_null = tuple(v for v in self.v_universe if v not in self.null_set)
        if len(non_null) < 2:
            return False
        # Check invariance across all null-preserving permutations sigma of V (F-01: s(sigma(v)) == s(v) on non-null V)
        for perm in permutations(self.v_universe):
            sigma = dict(zip(self.v_universe, perm))
            if not all((sigma[v] in self.null_set) == (v in self.null_set) for v in self.v_universe):
                continue
            if not all(self.s_fn(sigma[v]) == self.s_fn(v) for v in non_null):
                return False
            inv_sigma = {val: key for key, val in sigma.items()}
            for pi in SAMPLE_CARRIERS:
                for b in (False, True):
                    rv = self.r_fn(pi, b)
                    lit_orig = any(v in non_null and rv == self.s_fn(v) for v in self.v_universe)
                    lit_perm = any(
                        v in non_null and rv == self.s_fn(inv_sigma[v])
                        for v in self.v_universe
                    )
                    if lit_orig != lit_perm:
                        return False
        # Check invariance under enacted/comparator-preserving permutations tau of SAMPLE_CARRIERS
        for perm_pi in permutations(SAMPLE_CARRIERS):
            tau = dict(zip(SAMPLE_CARRIERS, perm_pi))
            if not all(
                tau[pi].is_enacted_reflective() == pi.is_enacted_reflective()
                for pi in SAMPLE_CARRIERS
            ):
                continue
            for pi in SAMPLE_CARRIERS:
                for b in (False, True):
                    if self.compatible_null_lift(pi, b) != self.compatible_null_lift(tau[pi], b):
                        return False
        return True

    def all_null_quantified(self) -> bool:
        if len(self.null_set) < 2:
            return False
        for pi in SAMPLE_CARRIERS:
            if pi.is_enacted_reflective() and self.antecedent_fn(pi, True):
                rv = self.r_fn(pi, True)
                if any(rv == self.s_fn(v0) for v0 in self.null_set):
                    return False
        return True


QUALIA4 = ("bot0", "bot1", "red", "green")
NULL_QUALIA4 = frozenset({"bot0", "bot1"})
S_QUALIA4 = {"bot0": False, "bot1": False, "red": True, "green": True}
S_DECEPTIVE_QUALIA4 = {"bot0": False, "bot1": False, "red": True, "green": False}


def make_fork_a_candidates() -> dict[str, ConstitutiveBridgeCandidate]:
    return {
        "passing": ConstitutiveBridgeCandidate(
            name="fork_a_passing",
            v_universe=QUALIA4,
            null_set=NULL_QUALIA4,
            r_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            s_fn=lambda v: S_QUALIA4[v],
            antecedent_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            bridge_premise_supplied=True,
        ),
        "deceptive_red_green": ConstitutiveBridgeCandidate(
            name="deceptive_red_green",
            v_universe=QUALIA4,
            null_set=NULL_QUALIA4,
            r_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            s_fn=lambda v: S_DECEPTIVE_QUALIA4[v],
            antecedent_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            bridge_premise_supplied=True,
        ),
        "publicly_grounded": ConstitutiveBridgeCandidate(
            name="publicly_grounded_unsupplied",
            v_universe=QUALIA4,
            null_set=NULL_QUALIA4,
            r_fn=lambda pi, _b: pi.is_enacted_reflective(),
            s_fn=lambda v: S_QUALIA4[v],
            antecedent_fn=lambda pi, _b: pi.is_enacted_reflective(),
            bridge_premise_supplied=False,
        ),
        "comparator_failing": ConstitutiveBridgeCandidate(
            name="comparator_failing",
            v_universe=QUALIA4,
            null_set=NULL_QUALIA4,
            r_fn=lambda _pi, b: b,
            s_fn=lambda v: S_QUALIA4[v],
            antecedent_fn=lambda _pi, b: b,
            bridge_premise_supplied=True,
        ),
        "nt_singleton_lit_failing": ConstitutiveBridgeCandidate(
            name="nt_singleton_lit_failing",
            v_universe=("bot0", "bot1", "redOnly"),
            null_set=NULL_QUALIA4,
            r_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            s_fn=lambda v: v == "redOnly",
            antecedent_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            bridge_premise_supplied=True,
        ),
        "designated_null_only": ConstitutiveBridgeCandidate(
            name="designated_null_only",
            v_universe=QUALIA4,
            null_set=NULL_QUALIA4,
            r_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            s_fn=lambda v: v != "bot0",
            antecedent_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            bridge_premise_supplied=True,
        ),
    }


# ============================================================================
# 2. Fork A (N=4 256-Trajectory & 4-Gate), Fork B (Fin 4 -> Fin 2), Fork C
# ============================================================================


def audit_fork_a_n4_and_gates() -> dict[str, object]:
    """Check 256 N=4 gradual-replacement trajectories and the 4-gate truth table."""
    # All 2^8 = 256 pairs of (4-step interior/endpoint phenomenal trajectory on N=4,
    # 4-entry noticing truth table over (public_state in {0,1}, phen in {False,True}))
    # where N=4 has 5 positions: phen_0 = True, phen_4 = False, interior in {F,T}^3 (8),
    # public_state in {0,1} (2), and all 16 noticing maps -> 8 * 2 * 16 = 256 trajectories!
    trajectory_count = 0
    public_grounded_sync_count = 0
    cross_fiber_sync_count = 0
    for pub in (0, 1):
        for interior in product((False, True), repeat=3):
            phen_chain = (True,) + interior + (False,)
            for table_bits in product((False, True), repeat=4):
                notice = {
                    (0, False): table_bits[0],
                    (0, True): table_bits[1],
                    (1, False): table_bits[2],
                    (1, True): table_bits[3],
                }
                trajectory_count += 1
                sync = all(
                    notice[(pub, phen_chain[i])] != notice[(pub, phen_chain[j])]
                    for i in range(5)
                    for j in range(5)
                    if phen_chain[i] != phen_chain[j]
                )
                cross_term = notice[(pub, True)] != notice[(pub, False)]
                if sync != cross_term:
                    raise AssertionError("NoticingSync <-> CrossFiberNoticingTerm violated")
                factors_public = notice[(pub, True)] == notice[(pub, False)]
                if factors_public and sync:
                    public_grounded_sync_count += 1
                if cross_term:
                    cross_fiber_sync_count += 1
    assert trajectory_count == 256
    assert public_grounded_sync_count == 0
    assert cross_fiber_sync_count == 128

    cands = make_fork_a_candidates()
    gate_table: dict[str, dict[str, bool]] = {}
    for key, cand in cands.items():
        gate_table[key] = {
            "non_circular": cand.non_circular_terms(),
            "excludes_comparator": cand.excludes_two_state_comparator(),
            "survives_nt": cand.survives_nt_bijection(),
            "all_null_quantified": cand.all_null_quantified(),
            "lit_null_lift": cand.compatible_null_lift(PI_STAR_FLAT, True),
            "dark_null_lift": cand.compatible_null_lift(PI_STAR_FLAT, False),
        }

    return {
        "n4_trajectories_checked": trajectory_count,
        "public_grounded_sync_count": public_grounded_sync_count,
        "cross_fiber_sync_count": cross_fiber_sync_count,
        "gate_table": gate_table,
    }


def audit_fork_b_surjective_fin4_to_fin2() -> dict[str, object]:
    """Enumerate all 14 surjections p : Fin 4 -> Fin 2 and 1,280 projectable deterministic transitions."""
    surjections = [p for p in product((0, 1), repeat=4) if set(p) == {0, 1}]
    assert len(surjections) == 14

    total_projectable = 0
    rigid_count = 0
    rigid_with_closed_section = 0
    rigid_no_transient = 0
    non_rigid_count = 0

    for p in surjections:
        fibs = ([e for e in range(4) if p[e] == 0], [e for e in range(4) if p[e] == 1])
        for step_u in product((0, 1), repeat=2):
            choices = [fibs[step_u[p[e]]] for e in range(4)]
            for step_e in product(*choices):
                total_projectable += 1
                autos = [
                    tau
                    for tau in permutations(range(4))
                    if all(
                        p[tau[e]] == p[e] and tau[step_e[e]] == step_e[tau[e]]
                        for e in range(4)
                    )
                ]
                if len(autos) == 1:
                    rigid_count += 1
                    closed_secs = [
                        (s0, s1)
                        for s0 in fibs[0]
                        for s1 in fibs[1]
                        if step_e[s0] == (s0 if step_u[0] == 0 else s1)
                        and step_e[s1] == (s0 if step_u[1] == 0 else s1)
                    ]
                    if closed_secs:
                        rigid_with_closed_section += 1
                    in_cycle: set[int] = set()
                    for e in range(4):
                        cur = e
                        seen: dict[int, int] = {}
                        for idx in range(5):
                            if cur in seen:
                                walk = cur
                                while True:
                                    in_cycle.add(walk)
                                    walk = step_e[walk]
                                    if walk == cur:
                                        break
                                break
                            seen[cur] = idx
                            cur = step_e[cur]
                    if len(in_cycle) == 4:
                        rigid_no_transient += 1
                else:
                    non_rigid_count += 1

    assert total_projectable == 1280
    assert rigid_count == 864
    assert non_rigid_count == 416
    assert rigid_with_closed_section == 384
    assert rigid_no_transient == 0

    # Verify the 2-input rigid Fin 4 -> Fin 2 lift (Attack.finiteRigidLift)
    p4 = (0, 1, 0, 1)
    step_e_2in = ((1, 0, 3, 2), (0, 1, 0, 1))
    step_u_2in = ((1, 0), (0, 1))
    sec_2in = (0, 1)
    for inp in (0, 1):
        for e in range(4):
            assert p4[step_e_2in[inp][e]] == step_u_2in[inp][p4[e]]
        for u in (0, 1):
            assert step_e_2in[inp][sec_2in[u]] == sec_2in[step_u_2in[inp][u]]
    autos_2in = [
        tau
        for tau in permutations(range(4))
        if all(p4[tau[e]] == p4[e] for e in range(4))
        and all(
            tau[step_e_2in[inp][e]] == step_e_2in[inp][tau[e]]
            for inp in (0, 1)
            for e in range(4)
        )
    ]
    assert autos_2in == [(0, 1, 2, 3)]

    # Verify 6-state non-product twisted bundle (ForkB.twistedBundle, AB-PHEN-17)
    base_6 = (0, 0, 1, 1, 1, 1)
    step_6 = (2, 3, 1, 0, 1, 0)
    spin_6 = (1, 0, 3, 2, 5, 4)
    assert all(base_6[spin_6[x]] == base_6[x] for x in range(6))
    assert all(base_6[step_6[x]] == 1 - base_6[x] for x in range(6))
    assert all(spin_6[step_6[x]] == step_6[spin_6[x]] for x in range(6))
    assert all(spin_6[x] != x and spin_6[spin_6[x]] == x for x in range(6))
    assert base_6.count(0) == 2 and base_6.count(1) == 4  # blocks Bool x F product typing

    return {
        "surjective_fin4_to_fin2_count": len(surjections),
        "total_projectable_deterministic_transitions": total_projectable,
        "rigid_transitions_count": rigid_count,
        "non_rigid_transitions_count": non_rigid_count,
        "rigid_with_closed_section_count": rigid_with_closed_section,
        "rigid_no_transient_stalk_count": rigid_no_transient,
        "two_input_rigid_aut_order": len(autos_2in),
        "twisted_bundle_fiber_sizes": [base_6.count(0), base_6.count(1)],
    }


def audit_ab_phen_08_acquaintance_equivalence() -> dict[str, object]:
    """Verify AB-PHEN-08 equivalence between separating relabel-invariant predicates and external Terms."""
    checked_tables = 0
    matched_equiv = 0
    for n in range(1, 4):
        u_elems = tuple(range(n))
        bij_list = [tuple(p) for p in permutations(u_elems)]
        for bits in product((False, True), repeat=2 * n):
            checked_tables += 1
            pred = {(u, b): bits[2 * u + (1 if b else 0)] for u in u_elems for b in (False, True)}
            separating = all(pred[(u, True)] and not pred[(u, False)] for u in u_elems)
            relabel_inv = all(
                pred[(sigma[u], b)] == pred[(u, b)]
                for sigma in bij_list
                for u in u_elems
                for b in (False, True)
            )
            lhs = separating and relabel_inv
            # External FirstPersonEncounterTerms map T : U -> Bool matching pred
            rhs = any(
                all(t_vals[u] for u in u_elems)
                and all(pred[(u, b)] == (t_vals[u] == b) for u in u_elems for b in (False, True))
                for t_vals in product((False, True), repeat=n)
            )
            assert lhs == rhs
            if lhs:
                matched_equiv += 1
    assert checked_tables == 4 + 16 + 64
    assert matched_equiv == 3
    return {
        "finite_predicates_checked": checked_tables,
        "exact_equivalence_positive_count": matched_equiv,
    }


FINITE_CARRIER_BASES: tuple[str, ...] = ("flat", "tidal", "comparator")
ENACTED_FINITE_BASES: tuple[str, ...] = ("flat", "tidal")


def is_enacted_finite_base(base_name: str) -> bool:
    return base_name in ENACTED_FINITE_BASES


def is_finite_fiber_bivalent(states: tuple[tuple[str, bool], ...]) -> bool:
    return all(
        any(b == u and p for b, p in states) and any(b == u and not p for b, p in states)
        for u in ENACTED_FINITE_BASES
    )


def audit_finite_carrier_base_models() -> dict[str, object]:
    """Enumerate all 1,554 exact Fin n -> FiniteCarrierBase x Bool maps (n = 1..4)."""
    pairs = tuple(product(FINITE_CARRIER_BASES, (False, True)))
    assert len(pairs) == 6

    models_checked = 0
    bivalent_by_size: dict[int, int] = {1: 0, 2: 0, 3: 0, 4: 0}
    coarse_false_positive_bivalent = 0
    fork_a_count = 0
    fork_b_candidate_count = 0
    other_non_bivalent_count = 0
    pairwise_overlap_count = 0
    reviewer_counterexample_seen = False
    reviewer_counterexample = (("flat", True), ("comparator", False), ("tidal", False))

    for size in (1, 2, 3, 4):
        for states in product(pairs, repeat=size):
            models_checked += 1
            fiber_bivalent = is_finite_fiber_bivalent(states)
            if fiber_bivalent:
                bivalent_by_size[size] += 1

            coarse_enacted_bivalent = (
                any(is_enacted_finite_base(b) and p for b, p in states)
                and any(is_enacted_finite_base(b) and not p for b, p in states)
            )
            if coarse_enacted_bivalent and not fiber_bivalent:
                coarse_false_positive_bivalent += 1
            if states == reviewer_counterexample:
                assert coarse_enacted_bivalent is True
                assert fiber_bivalent is False
                reviewer_counterexample_seen = True

            has_enacted = any(is_enacted_finite_base(b) for b, _ in states)
            finite_fork_a = has_enacted and all(
                (p if is_enacted_finite_base(b) else not p) for b, p in states
            )
            has_non_stable_fiber = any(
                b1 == b2 and p1 != p2 for b1, p1 in states for b2, p2 in states
            )
            finite_fork_b_candidate = has_non_stable_fiber and not fiber_bivalent

            hits = int(finite_fork_a) + int(finite_fork_b_candidate) + int(fiber_bivalent)
            if hits > 1:
                pairwise_overlap_count += 1
            if hits == 0:
                other_non_bivalent_count += 1
            if finite_fork_a:
                fork_a_count += 1
            if finite_fork_b_candidate:
                fork_b_candidate_count += 1

    assert models_checked == 6 + 36 + 216 + 1296
    assert models_checked == 1554
    assert bivalent_by_size[1] == 0 and bivalent_by_size[2] == 0 and bivalent_by_size[3] == 0
    assert bivalent_by_size[4] == 24
    assert pairwise_overlap_count == 0
    assert reviewer_counterexample_seen is True
    assert (
        fork_a_count
        + fork_b_candidate_count
        + sum(bivalent_by_size.values())
        + other_non_bivalent_count
        == models_checked
    )

    # Verify QualiaShadowView & UM-06 4th pillar on EnactedCarrierPi samples
    assert CLOSED_ENCOUNTER_TERMS.closes_stalk(PI_STAR_FLAT) is True
    assert PUBLIC_ONLY_ENCOUNTER_TERMS.closes_stalk(PI_STAR_FLAT) is False
    assert CLOSED_ENCOUNTER_TERMS.closes_stalk(COMPARATOR_PI_FLAT) is False
    assert PI_STAR_FLAT.public_trace() == PI_STAR_FLAT.public_trace()
    assert PI_STAR_FLAT.public_trace() != PI_STAR_TIDAL.public_trace()

    return {
        "finite_carrier_base_models_checked": models_checked,
        "finite_fiber_bivalent_n_le_3": (
            bivalent_by_size[1] + bivalent_by_size[2] + bivalent_by_size[3]
        ),
        "finite_fiber_bivalent_at_n4": bivalent_by_size[4],
        "finite_fiber_bivalent_total": sum(bivalent_by_size.values()),
        "coarse_false_positive_bivalent_count": coarse_false_positive_bivalent,
        "finite_fork_a_count": fork_a_count,
        "finite_fork_b_candidate_count": fork_b_candidate_count,
        "other_non_bivalent_or_dark_count": other_non_bivalent_count,
        "pairwise_overlap_count": pairwise_overlap_count,
        "reviewer_counterexample_verified": reviewer_counterexample_seen,
        "um06_closed_encounter_pi_star_flat": True,
        "um06_public_only_pi_star_flat": False,
        "um06_comparator_excluded": True,
    }


def verify_m4_swarm_receipt(
    receipt_path: Path = _DEFAULT_SWARM_RECEIPT_PATH,
) -> dict[str, object]:
    """Verify M4 swarm receipt custody, manifest/packet/attempt bindings, and tar.gz bundle."""
    if not receipt_path.is_file():
        raise ValueError(f"Missing M4 swarm receipt: {receipt_path}")
    raw = receipt_path.read_bytes()
    if b"\r" in raw:
        raise ValueError(f"CR byte detected in M4 swarm receipt: {receipt_path}")
    payload = json.loads(raw.decode("utf-8"))
    if not isinstance(payload, dict):
        raise ValueError("M4 swarm receipt root must be an object")
    if payload.get("AuthorityEffect") != "None":
        raise ValueError("M4 swarm receipt AuthorityEffect != 'None'")
    if payload.get("campaign") != "m4_dark_copy_fork":
        raise ValueError(f"Unexpected M4 swarm campaign: {payload.get('campaign')!r}")
    if payload.get("overall_status") != "COMPLETED":
        raise ValueError(f"M4 swarm overall_status != 'COMPLETED': {payload.get('overall_status')!r}")
    pkt_count = payload.get("packet_count")
    ver_count = payload.get("verified_count")
    if (
        type(pkt_count) is not int
        or type(ver_count) is not int
        or pkt_count != 5
        or ver_count != 5
    ):
        raise ValueError(
            f"Expected 5/5 VERIFIED packets in M4 swarm receipt, got {ver_count}/{pkt_count}"
        )

    swarm_mod = _load_swarm_module()
    manifest_path = _REPO_ROOT / _M4_MANIFEST_RELPATH
    manifest_sha = swarm_mod.sha256_lf_str(manifest_path.read_text(encoding="utf-8"))
    if (
        payload.get("manifest_relpath") != _M4_MANIFEST_RELPATH
        or payload.get("manifest_sha256") != manifest_sha
    ):
        raise ValueError("M4 swarm receipt manifest binding mismatch")
    campaign, specs = swarm_mod.parse_manifest(manifest_path)
    packets = payload.get("packets")
    if (
        campaign != payload["campaign"]
        or not isinstance(packets, list)
        or len(packets) != 5
        or len(specs) != 5
        or len({spec.packet_id for spec in specs}) != 5
    ):
        raise ValueError("Expected five distinct M4 manifest and receipt packet rows")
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
            raise ValueError(f"M4 swarm receipt packet binding mismatch for {spec.packet_id}")
        attempts = packet.get("attempts")
        if not isinstance(attempts, list) or not attempts:
            raise ValueError(f"M4 swarm receipt missing attempts for {spec.packet_id}")
        for index, attempt in enumerate(attempts):
            if (
                not isinstance(attempt, dict)
                or type(attempt.get("attempt_index")) is not int
                or attempt["attempt_index"] != index
            ):
                raise ValueError(f"M4 swarm receipt invalid attempts for {spec.packet_id}")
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
            raise ValueError(f"M4 swarm receipt final attempt mismatch for {spec.packet_id}")

    _endpoints, guard = swarm_mod.resolve_env_endpoints(_REPO_ROOT)
    bundle_arg = _DEFAULT_M4_BUNDLE_PATH if _DEFAULT_M4_BUNDLE_PATH.is_file() else None
    ok, errs = swarm_mod.verify_swarm_receipt(
        receipt_path, _REPO_ROOT, guard, bundle_path=bundle_arg
    )
    if not ok:
        raise ValueError(
            "M4 swarm artifact/bundle verification failed: " + "; ".join(errs)
        )

    return {
        "receipt_sha256": sha256_hex(raw),
        "manifest_sha256": payload.get("manifest_sha256"),
        "packet_count": pkt_count,
        "verified_packets": ver_count,
        "bundle_present": bundle_arg is not None,
    }


def build_full_summary() -> dict[str, object]:
    m4_swarm = verify_m4_swarm_receipt()
    return {
        "fork_a": audit_fork_a_n4_and_gates(),
        "fork_b": audit_fork_b_surjective_fin4_to_fin2(),
        "ab_phen_08": audit_ab_phen_08_acquaintance_equivalence(),
        "fork_c": audit_finite_carrier_base_models(),
        "m4_swarm": {
            "receipt_sha256": m4_swarm["receipt_sha256"],
            "manifest_sha256": m4_swarm["manifest_sha256"],
            "packet_count": m4_swarm["packet_count"],
            "verified_packets": m4_swarm["verified_packets"],
        },
        "open_bridges_preserved": ["CH-11", "UM-07", "SD-08A", "SD-08C", "SD-08D"],
        "fraction_scale_sanity": str(Fraction(1, 2)),
    }


# ============================================================================
# 3. Unit Test Suite (7 Generation Tests + 2 Replay-Only Receipt Tests)
# ============================================================================


class QualiaThreeWayVerdictTests(unittest.TestCase):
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

    def test_01_fork_a_n4_256_trajectories_and_four_gates(self) -> None:
        res = audit_fork_a_n4_and_gates()
        self.assertEqual(res["n4_trajectories_checked"], 256)
        self.assertEqual(res["public_grounded_sync_count"], 0)
        self.assertEqual(res["cross_fiber_sync_count"], 128)
        gt = res["gate_table"]
        assert isinstance(gt, dict)

        passing = gt["passing"]
        self.assertTrue(passing["non_circular"])
        self.assertTrue(passing["excludes_comparator"])
        self.assertTrue(passing["survives_nt"])
        self.assertTrue(passing["all_null_quantified"])
        self.assertFalse(passing["lit_null_lift"])
        self.assertTrue(passing["dark_null_lift"])

        deceptive = gt["deceptive_red_green"]
        self.assertTrue(deceptive["non_circular"])
        self.assertTrue(deceptive["excludes_comparator"])
        self.assertTrue(deceptive["all_null_quantified"])
        self.assertFalse(deceptive["survives_nt"])

        pg = gt["publicly_grounded"]
        self.assertTrue(pg["non_circular"])
        self.assertEqual(pg["lit_null_lift"], pg["dark_null_lift"])

        self.assertFalse(gt["comparator_failing"]["excludes_comparator"])
        self.assertFalse(gt["nt_singleton_lit_failing"]["survives_nt"])
        self.assertFalse(gt["designated_null_only"]["all_null_quantified"])
        self.assertTrue(gt["designated_null_only"]["lit_null_lift"])

    def test_02_fork_b_surjective_fin4_to_fin2_and_twisted_bundle(self) -> None:
        res = audit_fork_b_surjective_fin4_to_fin2()
        self.assertEqual(res["surjective_fin4_to_fin2_count"], 14)
        self.assertEqual(res["total_projectable_deterministic_transitions"], 1280)
        self.assertEqual(res["rigid_transitions_count"], 864)
        self.assertEqual(res["non_rigid_transitions_count"], 416)
        self.assertEqual(res["rigid_with_closed_section_count"], 384)
        self.assertEqual(res["rigid_no_transient_stalk_count"], 0)
        self.assertEqual(res["two_input_rigid_aut_order"], 1)
        self.assertEqual(res["twisted_bundle_fiber_sizes"], [2, 4])

    def test_03_ab_phen_08_acquaintance_vs_external_terms(self) -> None:
        res = audit_ab_phen_08_acquaintance_equivalence()
        self.assertEqual(res["finite_predicates_checked"], 84)
        self.assertEqual(res["exact_equivalence_positive_count"], 3)

    def test_04_fork_c_finite_carrier_base_models_and_um06(self) -> None:
        res = audit_finite_carrier_base_models()
        self.assertEqual(res["finite_carrier_base_models_checked"], 1554)
        self.assertEqual(res["finite_fiber_bivalent_n_le_3"], 0)
        self.assertEqual(res["finite_fiber_bivalent_at_n4"], 24)
        self.assertEqual(res["finite_fiber_bivalent_total"], 24)
        self.assertEqual(res["coarse_false_positive_bivalent_count"], 880)
        self.assertEqual(res["finite_fork_a_count"], 116)
        self.assertEqual(res["finite_fork_b_candidate_count"], 906)
        self.assertEqual(res["other_non_bivalent_or_dark_count"], 508)
        self.assertEqual(res["pairwise_overlap_count"], 0)
        self.assertTrue(res["reviewer_counterexample_verified"])
        self.assertTrue(res["um06_closed_encounter_pi_star_flat"])
        self.assertFalse(res["um06_public_only_pi_star_flat"])
        self.assertTrue(res["um06_comparator_excluded"])
        self.assertFalse(FirstPersonEncounterTerms(True, False, True).closes_stalk(PI_STAR_FLAT))
        self.assertFalse(FirstPersonEncounterTerms(True, True, False).closes_stalk(PI_STAR_FLAT))

    def test_05_m4_swarm_receipt_and_bundle_custody(self) -> None:
        info = verify_m4_swarm_receipt()
        self.assertEqual(info["packet_count"], 5)
        self.assertEqual(info["verified_packets"], 5)
        self.assertIsInstance(info["receipt_sha256"], str)
        self.assertEqual(len(str(info["receipt_sha256"])), 64)

        original = _DEFAULT_SWARM_RECEIPT_PATH.read_bytes()
        with tempfile.TemporaryDirectory() as scratch:
            receipt = Path(scratch) / "m4_swarm_receipt.json"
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
                        verify_m4_swarm_receipt(receipt)

    def test_06_pr547_review_regressions(self) -> None:
        def is_finite_fork_a(states: tuple[tuple[str, bool], ...]) -> bool:
            return any(is_enacted_finite_base(b) for b, _ in states) and all(
                (p if is_enacted_finite_base(b) else not p) for b, p in states
            )

        # Regression 1 [P1 #1]: HasForkAOnPi without self-reference separates lit vs unrestricted & dark-only
        fork_a_lit = (("flat", True), ("tidal", True), ("comparator", False))
        unrestricted_product = (
            ("flat", False),
            ("flat", True),
            ("tidal", False),
            ("tidal", True),
            ("comparator", False),
            ("comparator", True),
        )
        dark_only = (("flat", False), ("tidal", False))
        self.assertTrue(is_finite_fork_a(fork_a_lit))
        self.assertFalse(is_finite_fork_a(unrestricted_product))
        self.assertFalse(is_finite_fork_a(dark_only))

        # Regression 2 [P1 #2]: forkBQuiddityExtension positive witness & constantCarrierDark rejection
        quiddity_states = (
            ("flat", False),
            ("tidal", False),
            ("comparator", False),
            ("flat", True),
        )
        quiddity_proj = tuple(b for b, _ in quiddity_states)
        quiddity_step_e = (0, 1, 2, 0)
        quiddity_aut = [
            perm
            for perm in permutations(range(4))
            if all(quiddity_proj[perm[e]] == quiddity_proj[e] for e in range(4))
            and all(quiddity_step_e[perm[e]] == perm[quiddity_step_e[e]] for e in range(4))
        ]
        self.assertEqual(quiddity_aut, [(0, 1, 2, 3)])
        self.assertEqual(quiddity_proj[0], quiddity_proj[3])
        self.assertNotEqual(quiddity_states[0][1], quiddity_states[3][1])
        self.assertFalse(is_finite_fiber_bivalent(quiddity_states))

        constant_carrier_dark = (("flat", False), ("flat", False))
        self.assertFalse(any(b1 == b2 and p1 != p2 for b1, p1 in constant_carrier_dark for b2, p2 in constant_carrier_dark))
        self.assertFalse(is_finite_fork_a(constant_carrier_dark))
        self.assertFalse(is_finite_fiber_bivalent(constant_carrier_dark))

        # Regression 3 [P2 #3]: Reviewer counterexample fails exact FiniteFiberBivalence while passing coarse check
        counterex = (("flat", True), ("comparator", False), ("tidal", False))
        self.assertNotEqual(PI_STAR_FLAT.public_trace(), PI_STAR_TIDAL.public_trace())
        self.assertTrue(
            any(is_enacted_finite_base(b) and p for b, p in counterex)
            and any(is_enacted_finite_base(b) and not p for b, p in counterex)
        )
        self.assertFalse(is_finite_fiber_bivalent(counterex))

        # Regression 4 [P2 #4]: 24-permutation Bool x Bool rigidReset enumeration shows StrongBlock + product section coexist
        reset_states = (
            ("flat", False),
            ("flat", True),
            ("tidal", False),
            ("tidal", True),
        )
        reset_proj = tuple(b for b, _ in reset_states)
        reset_step_e = (0, 0, 2, 2)  # (u, b) -> (u, False)
        self.assertTrue(
            all(
                reset_proj[reset_step_e[e]] == reset_proj[e]
                for e in range(4)
            )
        )
        reset_aut = [
            perm
            for perm in permutations(range(4))
            if all(reset_proj[perm[e]] == reset_proj[e] for e in range(4))
            and all(reset_step_e[perm[e]] == perm[reset_step_e[e]] for e in range(4))
        ]
        self.assertEqual(len(list(permutations(range(4)))), 24)
        self.assertEqual(reset_aut, [(0, 1, 2, 3)])
        self.assertEqual(reset_proj[0], reset_proj[1])
        self.assertNotEqual(reset_states[0][1], reset_states[1][1])
        self.assertTrue(is_finite_fiber_bivalent(reset_states))

        # Regression 5 [P2 #5]: Wrong supplied stepU breaks StepProjectable without nondeterminism
        wrong_proj = (0, 1)
        wrong_step_e = (0, 1)
        supplied_step_u = (1, 0)
        forward_deterministic = all(
            wrong_proj[wrong_step_e[x]] == wrong_proj[wrong_step_e[y]]
            for x in range(2)
            for y in range(2)
            if wrong_proj[x] == wrong_proj[y]
        )
        self.assertTrue(forward_deterministic)
        self.assertFalse(
            all(
                wrong_proj[wrong_step_e[e]] == supplied_step_u[wrong_proj[e]]
                for e in range(2)
            )
        )

    def test_semantic_mutants_rejected(self) -> None:
        # Mutant 1: Publicly grounded candidate smuggling Bool discrimination fails NonCircularTerms
        smuggling_mutant = ConstitutiveBridgeCandidate(
            name="smuggling_mutant",
            v_universe=QUALIA4,
            null_set=NULL_QUALIA4,
            r_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            s_fn=lambda v: S_QUALIA4[v],
            antecedent_fn=lambda pi, b: pi.is_enacted_reflective() and b,
            bridge_premise_supplied=False,
        )
        self.assertFalse(smuggling_mutant.non_circular_terms())

        # Mutant 2: Comparator parity candidate fails ExcludesTwoStateComparator (AB-PHEN-04)
        cands = make_fork_a_candidates()
        self.assertFalse(cands["comparator_failing"].excludes_two_state_comparator())

        # Mutant 3: Designated-null-only candidate fails AllNullQuantified (AB-PHEN-16)
        self.assertFalse(cands["designated_null_only"].all_null_quantified())

        # Mutant 4: Broken non-projectable transition over twisted 6-state bundle fails determinism
        base_6 = (0, 0, 1, 1, 1, 1)
        bad_step_6 = (2, 1, 1, 0, 1, 0)  # base_6[0]=base_6[1]=0 yet base_6[2]=1 != base_6[1]=0
        self.assertEqual(base_6[0], base_6[1])
        self.assertNotEqual(base_6[bad_step_6[0]], base_6[bad_step_6[1]])

        # Mutant 5: Leaky encounter valuation admitting comparator or unconfirmed account fails check
        def leaky_closes_stalk(enc: FirstPersonEncounterTerms, _pi: CarrierSample) -> bool:
            return enc.excludes_two_state_comparator  # ignores sealed_account_confirmed & reflective

        self.assertTrue(leaky_closes_stalk(PUBLIC_ONLY_ENCOUNTER_TERMS, COMPARATOR_PI_FLAT))
        self.assertFalse(PUBLIC_ONLY_ENCOUNTER_TERMS.closes_stalk(COMPARATOR_PI_FLAT))

    def test_receipt_binding_when_present(self) -> None:
        verify_receipt_file(_DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_with_stale_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_root = Path(tmp_dir)
            custom_out = tmp_root / "custom_m4_receipt.json"
            written = write_receipt(custom_out, verbosity=0)
            self.assertEqual(written["status"], "PASS")
            self.assertEqual(written["generation_tests_run"], 8)
            self.assertEqual(written["generation_tests_passed"], 8)
            verify_receipt_file(custom_out)
            self.assertNotIn(b"\r", custom_out.read_bytes())


def _discover_test_partition() -> tuple[list[str], list[str], list[str]]:
    all_names = sorted(
        name
        for name in dir(QualiaThreeWayVerdictTests)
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
        raise ValueError(f"Missing M4 qualia verdict receipt: {receipt_path}")
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR byte detected in {receipt_path}")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if (
        payload.get("AuthorityEffect") != "None"
        or payload.get("schema")
        != "omega_codex.chalmers.qualia_three_way_verdict.v1"
        or payload.get("status") != "PASS"
        or payload.get("arithmetic_domain") != "exact_int_bool_fraction_only"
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
        QualiaThreeWayVerdictTests(name) for name in gen_names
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
        "schema": "omega_codex.chalmers.qualia_three_way_verdict.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "generation_command": f"py -3.12 {rel_src} --write-receipt {rel_out}",
        "command": f"py -3.12 {rel_src} -v",
        "python_version": platform.python_version(),
        "arithmetic_domain": "exact_int_bool_fraction_only",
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
            prog="qualia_three_way_verdict_audit.py",
            description="Generate and bind-verify Slice M4 qualia three-way verdict receipt.",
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

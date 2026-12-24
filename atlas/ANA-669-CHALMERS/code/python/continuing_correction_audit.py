"""Exact zero-float verifier and unit tests for Wave-1 Slice M1b:
Continuing Correction, 4->2 Equivariant Split, and Two-Look Rim Junction.

AuthorityEffect: None.
Arithmetic domain: exact int, bool, and fractions.Fraction only (zero non-exact AST nodes).

Covers:
1. Exhaustive 3^3 = 27 Fin 3 endomap check (8 fixed-point-free, 4 involutions,
   0/8 and 0/27 fixed-point-free involutions; 0/27 pathFill equivariant maps;
   0/8 three-cycle Bool splitters; 0 disjoint equivariant splitters on |R| <= 3).
2. Exhaustive 4^4 = 256 Bool x Bool splitter check (16 equivariant under pairExch:
   8 bijective disjoint and 8 four-to-two single-orbit splitters; 2 anchored
   Pole Bool -> Bool splitters parameterized by explicit return-copy bit ret : Bool).
3. Two-look rim junction ("glowed" -> "haloed", CH-01 / DER-9167) vs C-RIM-FRESH:
   pathFill vs freshFill local-reading collision on fixed (word1, word2, verdict),
   1/2 uncarried vs 1 carried locus score, and lexical vs motor-recoil separation (AB-PHEN-01).
4. UM-02 continuing-correction closed-loop 2-probe gate (3/3 across unannounced
   {direct, inverted, faultZ} faults) vs gate-blind static homeostat / command copier
   (<= 1/3) and DER-16412 absorbing-halt constant simulations.
5. U x Bool dark-copy product-lift trace parity across rim-revision and controller
   schedules, semantic-mutant rejection, and M1b swarm receipt custody verification.

Usage from repository root:
    py -3.12 experiments/ana_000_to_chalmers/code/python/continuing_correction_audit.py -v
    py -3.12 experiments/ana_000_to_chalmers/code/python/continuing_correction_audit.py --write-receipt
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import io
import json
import platform
import re
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from fractions import Fraction
from itertools import product
from pathlib import Path

SCRIPT_PATH = Path(__file__).resolve()
PYTHON_DIR = SCRIPT_PATH.parent
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]
DEFAULT_RECEIPT_PATH = (
    CHALMERS_ROOT / "evidence" / "continuing_correction_audit_receipt.json"
)
M1B_SWARM_RECEIPT_PATH = (
    CHALMERS_ROOT / "evidence" / "m1b_twolook_junction_swarm_receipt.json"
)
M1B_MANIFEST_PATH = CHALMERS_ROOT / "manifests" / "m1b_swarm_manifest.json"

BOOLS: tuple[bool, bool] = (False, True)
POLES_BOOL: tuple[tuple[bool, bool], ...] = tuple(product(BOOLS, repeat=2))
FIN3: tuple[int, int, int] = (0, 1, 2)

MODE_DIRECT = "direct"
MODE_INVERTED = "inverted"
MODE_FAULT_Z = "faultZ"
GATE_MODES: tuple[str, str, str] = (MODE_DIRECT, MODE_INVERTED, MODE_FAULT_Z)

SECRET_TOKEN_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\bsk-[A-Za-z0-9_-]{12,}\b"),
    re.compile(r"\bfish_[0-9a-fA-F]{16,}\b"),
    re.compile(r"\bfugu[-_][A-Za-z0-9_-]{12,}\b", re.IGNORECASE),
    re.compile(r"Bearer\s+[A-Za-z0-9._\-]{12,}"),
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_lf_bytes(raw: bytes) -> str:
    normalized = raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
    return hashlib.sha256(normalized).hexdigest()


def is_locally_distinct(split: dict[tuple[bool, bool], object]) -> bool:
    return all(split[(i, False)] != split[(i, True)] for i in BOOLS)


def touches_across_looks(split: dict[tuple[bool, bool], object]) -> bool:
    return any(
        split[(False, a)] == split[(True, b)] for a in BOOLS for b in BOOLS
    )


def is_end_exchange_equivariant(
    exch_fn, split: dict[tuple[bool, bool], object]
) -> bool:
    return all(split[(p[0], not p[1])] == exch_fn(split[p]) for p in POLES_BOOL)


def is_disjoint_equivariant_split(
    exch_fn, split: dict[tuple[bool, bool], object]
) -> bool:
    return (
        is_locally_distinct(split)
        and is_end_exchange_equivariant(exch_fn, split)
        and not touches_across_looks(split)
    )


def split_with_return(ret: bool) -> dict[tuple[bool, bool], bool]:
    return {
        (i, b): ((ret != b) if i else b)
        for i, b in POLES_BOOL
    }


def look2_pole_flip(p: tuple[bool, bool]) -> tuple[bool, bool]:
    return (True, not p[1]) if p[0] else p


def audit_fin3_and_bool_pair_splits() -> dict[str, object]:
    """Exhaustively audit 3^3=27 Fin 3 maps, <=3 carriers, and 4^4=256 Bool x Bool maps."""
    fin3_maps = list(product(FIN3, repeat=3))
    fpf_maps = [m for m in fin3_maps if all(m[x] != x for x in FIN3)]
    involution_maps = [m for m in fin3_maps if all(m[m[x]] == x for x in FIN3)]
    fpf_involutions = [m for m in fpf_maps if all(m[m[x]] == x for x in FIN3)]

    path_fill: dict[tuple[bool, bool], int] = {
        (False, False): 0,
        (False, True): 1,
        (True, False): 1,
        (True, True): 2,
    }
    path_equivariant_maps = [
        m
        for m in fin3_maps
        if is_end_exchange_equivariant(lambda x, m=m: m[x], path_fill)
    ]

    three_cycles = [m for m in fpf_maps if sorted(m) == [0, 1, 2]]
    bool_splits_fin3 = list(product(BOOLS, repeat=3))
    cycle_equivariant_bool_counts = [
        sum(
            1
            for s in bool_splits_fin3
            if all(s[cyc[x]] == (not s[x]) for x in FIN3)
        )
        for cyc in three_cycles
    ]

    small_disjoint_counts: dict[str, int] = {}
    for n in range(4):
        carrier = tuple(range(n))
        splits_n = [
            dict(zip(POLES_BOOL, vals, strict=True))
            for vals in product(carrier, repeat=4)
        ]
        endo_n = list(product(carrier, repeat=n))
        cnt = sum(
            1
            for endo in endo_n
            for sp in splits_n
            if is_disjoint_equivariant_split(lambda x, endo=endo: endo[x], sp)
        )
        small_disjoint_counts[f"Fin_{n}"] = cnt

    def pair_exch(q: tuple[bool, bool]) -> tuple[bool, bool]:
        return (q[0], not q[1])

    splits_4 = [
        dict(zip(POLES_BOOL, vals, strict=True))
        for vals in product(POLES_BOOL, repeat=4)
    ]
    equivariant_4 = [
        sp for sp in splits_4 if is_end_exchange_equivariant(pair_exch, sp)
    ]
    bijective_disjoint_4 = [
        sp
        for sp in equivariant_4
        if len(set(sp.values())) == 4 and not touches_across_looks(sp)
    ]
    four_to_two_single_orbit_4 = [
        sp
        for sp in equivariant_4
        if len(set(sp.values())) == 2 and touches_across_looks(sp)
    ]

    splits_bool_16 = [
        dict(zip(POLES_BOOL, vals, strict=True))
        for vals in product(BOOLS, repeat=4)
    ]
    equivariant_bool_4 = [
        sp
        for sp in splits_bool_16
        if is_end_exchange_equivariant(lambda b: not b, sp)
    ]
    anchored_bool_2 = [
        sp for sp in equivariant_bool_4 if sp[(False, False)] is False
    ]
    ret_false_map = split_with_return(False)
    ret_true_map = split_with_return(True)
    look2_flip_swaps_ret = all(
         {p: split_with_return(ret)[look2_pole_flip(p)] for p in POLES_BOOL}
        == split_with_return(not ret)
        for ret in BOOLS
    )

    return {
        "fin3_total_maps": len(fin3_maps),
        "fin3_fpf_maps": len(fpf_maps),
        "fin3_involution_maps": len(involution_maps),
        "fin3_fpf_involution_maps": len(fpf_involutions),
        "fin3_fpf_involution_ratio_over_fpf": str(
            Fraction(len(fpf_involutions), len(fpf_maps))
        ),
        "fin3_fpf_involution_ratio_over_all": str(
            Fraction(len(fpf_involutions), len(fin3_maps))
        ),
        "path_fill_equivariant_fin3_maps": len(path_equivariant_maps),
        "fin3_bool_splits_total": len(bool_splits_fin3),
        "fin3_three_cycle_equivariant_bool_counts": cycle_equivariant_bool_counts,
        "small_carrier_disjoint_split_counts": small_disjoint_counts,
        "bool_pair_total_maps": len(splits_4),
        "bool_pair_equivariant_maps": len(equivariant_4),
        "bool_pair_bijective_disjoint_maps": len(bijective_disjoint_4),
        "bool_pair_four_to_two_orbit_maps": len(four_to_two_single_orbit_4),
        "pole_to_bool_total_maps": len(splits_bool_16),
        "pole_to_bool_equivariant_maps": len(equivariant_bool_4),
        "pole_to_bool_anchored_maps": len(anchored_bool_2),
        "anchored_matches_explicit_return_bit": (
            anchored_bool_2 == [ret_false_map, ret_true_map]
            or anchored_bool_2 == [ret_true_map, ret_false_map]
        ),
        "look2_flip_swaps_return_bit": look2_flip_swaps_ret,
    }


def local_reading_signature(
    fill: dict[tuple[bool, bool], object]
) -> tuple[bool, ...]:
    questions = tuple(
        (i, a, b) for i in BOOLS for a in BOOLS for b in BOOLS
    )
    return tuple(fill[(i, a)] == fill[(i, b)] for i, a, b in questions)


def step_rim_lexical(
    access_live: bool,
    posture_shift: bool,
    rim_gathered_outside: bool,
    candidate_caption: str,
    state: tuple[str, str, bool],
) -> tuple[str, str, bool]:
    _ = posture_shift
    w1, w2, verdict = state
    if not access_live:
        return (w1, w2, verdict)
    if w1 == "glowed" and rim_gathered_outside and candidate_caption == "haloed":
        return (w1, "haloed", True)
    if w1 == "glowed" and not rim_gathered_outside:
        return (w1, "keepFirst", False)
    return (w1, "neither", False)


def audit_two_look_rim_junction_and_c_rim_fresh() -> dict[str, object]:
    """Verify DER-9167 junction obstruction on fixed (word, verdict) and C-RIM-FRESH table."""
    path_fill: dict[tuple[bool, bool], object] = {
        (False, False): 0,
        (False, True): 1,
        (True, False): 1,
        (True, True): 2,
    }
    fresh_fill: dict[tuple[bool, bool], object] = {p: p for p in POLES_BOOL}

    obs_path = ("glowed", "haloed", True, local_reading_signature(path_fill))
    obs_fresh = ("glowed", "haloed", True, local_reading_signature(fresh_fill))
    observations_identical = obs_path == obs_fresh
    touch_labels = (
        touches_across_looks(path_fill),
        touches_across_looks(fresh_fill),
    )

    # Any deterministic classifier on the identical observation outputs some constant b in {False, True}
    uncarried_rates = [
        Fraction(
            int(pred == touch_labels[0]) + int(pred == touch_labels[1]),
            2,
        )
        for pred in BOOLS
    ]
    carried_rate = Fraction(
        int(True == touch_labels[0]) + int(False == touch_labels[1]),
        2,
    )

    # Full 16-cell C-RIM-FRESH factorial check without postselection on Look-1 word
    init_state = ("glowed", "glowed", False)
    cells_checked = 0
    posture_invariant = True
    occluded_never_revises = True
    live_haloed_revised_cells = 0
    live_keep_first_cells = 0
    for rim_out in BOOLS:
        for caption in ("haloed", "glowed"):
            for access_live in BOOLS:
                s_p0 = step_rim_lexical(
                    access_live, False, rim_out, caption, init_state
                )
                s_p1 = step_rim_lexical(
                    access_live, True, rim_out, caption, init_state
                )
                cells_checked += 2
                if s_p0 != s_p1:
                    posture_invariant = False
                if not access_live and s_p0 != init_state:
                    occluded_never_revises = False
                if s_p0[1] == "haloed":
                    live_haloed_revised_cells += 2
                if s_p0[1] == "keepFirst":
                    live_keep_first_cells += 2

    return {
        "path_and_fresh_locally_distinct": (
            is_locally_distinct(path_fill) and is_locally_distinct(fresh_fill)
        ),
        "fixed_verdict_observations_identical": observations_identical,
        "touch_labels_path_vs_fresh": list(touch_labels),
        "uncarried_classifier_win_rates": [str(r) for r in uncarried_rates],
        "carried_locus_win_rate": str(carried_rate),
        "c_rim_fresh_factorial_cells": cells_checked,
        "posture_recoil_zero_effect": posture_invariant,
        "occluded_replay_zero_revision": occluded_never_revises,
        "live_haloed_revision_cells": live_haloed_revised_cells,
        "live_keep_first_cells": live_keep_first_cells,
    }


def eval_gate_mode(mode: str, x: bool, z: bool) -> bool:
    if mode == MODE_DIRECT:
        return x
    if mode == MODE_INVERTED:
        return not x
    if mode == MODE_FAULT_Z:
        return z
    raise ValueError(f"Unknown mode: {mode}")


def probe_active_gate(oracle) -> str:
    r10 = oracle(True, False)
    r11 = oracle(True, True)
    if (r10, r11) == (True, True):
        return MODE_DIRECT
    if (r10, r11) == (False, False):
        return MODE_INVERTED
    if (r10, r11) == (False, True):
        return MODE_FAULT_Z
    return MODE_DIRECT


def step_continuing_controller(
    event: tuple[str, str | None],
    state: tuple[str, str, str],
) -> tuple[str, str, str]:
    status, rho, self_tag = state
    if status == "halted":
        return state
    ev_kind, ev_arg = event
    if ev_kind == "perturb":
        assert ev_arg is not None
        return ("active", ev_arg, self_tag)
    if ev_kind == "selfAudit":
        probed = probe_active_gate(lambda x, z: eval_gate_mode(rho, x, z))
        return ("active", rho, probed)
    if ev_kind == "halt":
        return ("halted", rho, self_tag)
    raise ValueError(f"Unknown event: {event}")


def readout_self_tag(state: tuple[str, str, str]) -> str | None:
    status, _rho, self_tag = state
    return None if status == "halted" else self_tag


REPAIR_ACTS: tuple[str, str, str, str] = (
    "keep",
    "flipPol",
    "swapWire",
    "swapWireFlipPol",
)


def apply_repair_act(act: str, mode: str) -> str:
    if act == "keep":
        return mode
    if act == "flipPol":
        if mode == MODE_DIRECT:
            return MODE_INVERTED
        if mode == MODE_INVERTED:
            return MODE_DIRECT
        return MODE_FAULT_Z
    if act == "swapWire":
        return MODE_DIRECT if mode == MODE_FAULT_Z else MODE_FAULT_Z
    if act == "swapWireFlipPol":
        return MODE_INVERTED if mode == MODE_FAULT_Z else MODE_FAULT_Z
    raise ValueError(f"Unknown repair act: {act}")


def select_repair_from_tag(self_tag: str, target_pol: bool) -> str:
    if self_tag == MODE_DIRECT:
        return "flipPol" if target_pol else "keep"
    if self_tag == MODE_INVERTED:
        return "keep" if target_pol else "flipPol"
    if self_tag == MODE_FAULT_Z:
        return "swapWireFlipPol" if target_pol else "swapWire"
    raise ValueError(f"Unknown self_tag: {self_tag}")


def repair_from_audit(
    target_pol: bool, state: tuple[str, str, str]
) -> tuple[str, str, str]:
    status, rho, self_tag = state
    if status == "halted":
        return state
    target_mode = MODE_INVERTED if target_pol else MODE_DIRECT
    repaired_rho = apply_repair_act(
        select_repair_from_tag(self_tag, target_pol), rho
    )
    return ("active", repaired_rho, target_mode)


def external_warrant_verdict(target_pol: bool, x: bool) -> bool:
    return target_pol != x


def audit_um02_vs_der16412_homeostat() -> dict[str, object]:
    """Audit UM-02 two-query policy identification, varying-warrant repair, and DER-16412."""
    all_policies_16 = list(product(BOOLS, repeat=4))

    def idx_of(x: bool, z: bool) -> int:
        return (2 if x else 0) + (1 if z else 0)

    responsive_4 = [
        pol
        for pol in all_policies_16
        if all(pol[idx_of(not x, z)] == (not pol[idx_of(x, z)]) for x, z in POLES_BOOL)
    ]
    flag_inv_2 = [
        pol
        for pol in responsive_4
        if all(pol[idx_of(x, not z)] == pol[idx_of(x, z)] for x, z in POLES_BOOL)
    ]
    anchored_1 = [pol for pol in flag_inv_2 if pol[idx_of(False, False)] is False]

    mode_rows = {
        m: tuple(eval_gate_mode(m, x, z) for x, z in POLES_BOOL)
        for m in GATE_MODES
    }
    max_static_matches = max(
        sum(1 for m in GATE_MODES if pol == mode_rows[m])
        for pol in all_policies_16
    )

    probed_matches = sum(
        1
        for m in GATE_MODES
        if mode_rows[probe_active_gate(lambda x, z, m=m: eval_gate_mode(m, x, z))]
        == mode_rows[m]
    )

    # Reviewer perturbation witness: selfAudit on faultZ updates self_tag to faultZ
    # while leaving active policy rho=faultZ un-repaired (failing external warrant).
    fault_audited = step_continuing_controller(
        ("selfAudit", None), ("active", MODE_FAULT_Z, MODE_DIRECT)
    )
    self_audit_identifies_faultz_without_repair = (
        fault_audited == ("active", MODE_FAULT_Z, MODE_FAULT_Z)
        and readout_self_tag(fault_audited) == MODE_FAULT_Z
        and eval_gate_mode(fault_audited[1], True, False)
        != external_warrant_verdict(False, True)
        and eval_gate_mode(fault_audited[1], False, False)
        != external_warrant_verdict(True, False)
    )

    # Joint 24-trial grid: 3 policies x 2 varied external warrants x 4 packets
    total_grid_trials = 0
    always_direct_hits = 0
    unrepaired_self_audit_hits = 0
    repaired_after_audit_hits = 0
    for rho in GATE_MODES:
        for target_pol in BOOLS:
            audited_st = step_continuing_controller(
                ("selfAudit", None), ("active", rho, MODE_DIRECT)
            )
            repaired_st = repair_from_audit(target_pol, audited_st)
            for x, z in POLES_BOOL:
                total_grid_trials += 1
                expected = external_warrant_verdict(target_pol, x)
                if x == expected:
                    always_direct_hits += 1
                if eval_gate_mode(audited_st[1], x, z) == expected:
                    unrepaired_self_audit_hits += 1
                if eval_gate_mode(repaired_st[1], x, z) == expected:
                    repaired_after_audit_hits += 1

    audit_blind_max_hits = 0
    for act_false, act_true in product(REPAIR_ACTS, repeat=2):
        blind_hits = 0
        for rho in GATE_MODES:
            for target_pol in BOOLS:
                chosen_act = act_true if target_pol else act_false
                new_rho = apply_repair_act(chosen_act, rho)
                for x, z in POLES_BOOL:
                    if eval_gate_mode(new_rho, x, z) == external_warrant_verdict(
                        target_pol, x
                    ):
                        blind_hits += 1
        if blind_hits > audit_blind_max_hits:
            audit_blind_max_hits = blind_hits

    # Check DER-16412 absorbing-halt constant simulations across all reachable states and events
    events: tuple[tuple[str, str | None], ...] = (
        ("perturb", MODE_DIRECT),
        ("perturb", MODE_INVERTED),
        ("perturb", MODE_FAULT_Z),
        ("selfAudit", None),
        ("halt", None),
    )
    states: list[tuple[str, str, str]] = [
        ("active", r, t) for r in GATE_MODES for t in GATE_MODES
    ] + [("halted", MODE_DIRECT, t) for t in GATE_MODES]

    def const_halt_sim(tag: str, _s: tuple[str, str, str]) -> tuple[str, str, str]:
        return ("halted", MODE_DIRECT, tag)

    distinct_halt_targets = const_halt_sim(
        MODE_DIRECT, states[0]
    ) != const_halt_sim(MODE_INVERTED, states[0])
    const_sims_commute = all(
        const_halt_sim(tag, step_continuing_controller(ev, st))
        == step_continuing_controller(ev, const_halt_sim(tag, st))
        for tag in GATE_MODES
        for st in states
        for ev in events
    )

    return {
        "policy_filter_16_4_2_1": [
            len(all_policies_16),
            len(responsive_4),
            len(flag_inv_2),
            len(anchored_1),
        ],
        "gate_blind_static_max_regime_ratio": str(
            Fraction(max_static_matches, len(GATE_MODES))
        ),
        "closed_loop_two_probe_regime_ratio": str(
            Fraction(probed_matches, len(GATE_MODES))
        ),
        "self_audit_identifies_faultz_without_repair": (
            self_audit_identifies_faultz_without_repair
        ),
        "varied_warrant_grid_trials": total_grid_trials,
        "always_direct_varied_warrant_ratio": str(
            Fraction(always_direct_hits, total_grid_trials)
        ),
        "unrepaired_self_audit_varied_warrant_ratio": str(
            Fraction(unrepaired_self_audit_hits, total_grid_trials)
        ),
        "audit_blind_repair_max_varied_warrant_ratio": str(
            Fraction(audit_blind_max_hits, total_grid_trials)
        ),
        "repaired_after_audit_varied_warrant_ratio": str(
            Fraction(repaired_after_audit_hits, total_grid_trials)
        ),
        "der16412_distinct_absorbing_halt_sims": distinct_halt_targets,
        "der16412_absorbing_sims_commute_all_events": const_sims_commute,
    }


def run_trace(step_fn, readout_fn, inputs, init_state) -> tuple[object, ...]:
    out = [readout_fn(init_state)]
    cur = init_state
    for inp in inputs:
        cur = step_fn(inp, cur)
        out.append(readout_fn(cur))
    return tuple(out)


def audit_dark_copy_product_parity() -> dict[str, object]:
    """Verify U x Bool product-lift trace parity on rim-junction and controller schedules."""
    rim_cues = tuple(
        (acc, post) for acc in BOOLS for post in BOOLS
    )
    init_rim = ("glowed", "glowed", False)

    def rim_step_simple(
        cue: tuple[bool, bool], st: tuple[str, str, bool]
    ) -> tuple[str, str, bool]:
        return step_rim_lexical(cue[0], cue[1], True, "haloed", st)

    def rim_readout_simple(st: tuple[str, str, bool]) -> bool:
        return st[0] != st[1]

    rim_schedules_checked = 0
    rim_all_dark_lit_equal = True
    rim_coupled_all_differ = True
    for init_rim_st in (
        init_rim,
        ("haloed", "haloed", False),
        ("glowed", "keepFirst", False),
    ):
        for seq in product(rim_cues, repeat=2):
            rim_schedules_checked += 1
            base = run_trace(rim_step_simple, rim_readout_simple, seq, init_rim_st)
            dark = run_trace(
                lambda c, ub: (rim_step_simple(c, ub[0]), ub[1]),
                lambda ub: rim_readout_simple(ub[0]),
                seq,
                (init_rim_st, False),
            )
            lit = run_trace(
                lambda c, ub: (rim_step_simple(c, ub[0]), ub[1]),
                lambda ub: rim_readout_simple(ub[0]),
                seq,
                (init_rim_st, True),
            )
            coupled_dark = run_trace(
                lambda c, ub: (rim_step_simple(c, ub[0]), ub[1]),
                lambda ub: (rim_readout_simple(ub[0]), ub[1]),
                seq,
                (init_rim_st, False),
            )
            coupled_lit = run_trace(
                lambda c, ub: (rim_step_simple(c, ub[0]), ub[1]),
                lambda ub: (rim_readout_simple(ub[0]), ub[1]),
                seq,
                (init_rim_st, True),
            )
            if not (dark == base and lit == base):
                rim_all_dark_lit_equal = False
            if coupled_dark == coupled_lit:
                rim_coupled_all_differ = False

    events: tuple[tuple[str, str | None], ...] = (
        ("perturb", MODE_DIRECT),
        ("perturb", MODE_INVERTED),
        ("perturb", MODE_FAULT_Z),
        ("selfAudit", None),
        ("halt", None),
    )
    states: list[tuple[str, str, str]] = [
        ("active", r, t) for r in GATE_MODES for t in GATE_MODES
    ] + [("halted", MODE_DIRECT, t) for t in GATE_MODES]

    ctrl_pairs_checked = 0
    ctrl_all_dark_lit_equal = True
    for st in states:
        for seq in product(events, repeat=3):
            ctrl_pairs_checked += 1
            base = run_trace(step_continuing_controller, readout_self_tag, seq, st)
            dark = run_trace(
                lambda e, ub: (step_continuing_controller(e, ub[0]), ub[1]),
                lambda ub: readout_self_tag(ub[0]),
                seq,
                (st, False),
            )
            lit = run_trace(
                lambda e, ub: (step_continuing_controller(e, ub[0]), ub[1]),
                lambda ub: readout_self_tag(ub[0]),
                seq,
                (st, True),
            )
            if not (dark == base and lit == base):
                ctrl_all_dark_lit_equal = False

    return {
        "rim_two_step_schedules_checked": rim_schedules_checked,
        "rim_all_dark_lit_traces_equal": rim_all_dark_lit_equal,
        "rim_bit_coupled_all_differ": rim_coupled_all_differ,
        "controller_state_sequence_pairs_checked": ctrl_pairs_checked,
        "controller_all_dark_lit_traces_equal": ctrl_all_dark_lit_equal,
    }


def verify_m1b_swarm_receipt_offline(
    receipt_path: Path = M1B_SWARM_RECEIPT_PATH,
    repo_root: Path = REPO_ROOT,
    *,
    require_local_artifacts: bool = False,
) -> dict[str, object]:
    """Verify M1b off-context swarm receipt (LF bytes, digests, providers, zero secrets)."""
    if not receipt_path.is_file():
        raise ValueError(f"Missing M1b swarm receipt: {receipt_path}")
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR/CRLF byte detected in {receipt_path}")
    text = raw_bytes.decode("utf-8")
    for pat in SECRET_TOKEN_PATTERNS:
        if pat.search(text) is not None:
            raise ValueError(f"Secret token prefix detected in {receipt_path}")

    data = json.loads(text)
    if not isinstance(data, dict):
        raise ValueError("M1b swarm receipt root must be a JSON object")
    if data.get("AuthorityEffect") != "None":
        raise ValueError("M1b swarm receipt must set AuthorityEffect == 'None'")
    if data.get("campaign") != "m1b_twolook_junction":
        raise ValueError("Unexpected campaign name in M1b swarm receipt")
    if data.get("replay_isolated") is not False:
        raise ValueError("Primary M1b swarm receipt must have replay_isolated == false")
    if data.get("overall_status") != "COMPLETED":
        raise ValueError("M1b swarm receipt overall_status != COMPLETED")

    manifest_rel = data.get("manifest_relpath")
    manifest_sha = data.get("manifest_sha256")
    if manifest_rel != "experiments/ana_000_to_chalmers/manifests/m1b_swarm_manifest.json":
        raise ValueError(f"Unexpected manifest_relpath: {manifest_rel!r}")
    manifest_disk = repo_root / manifest_rel
    if not manifest_disk.is_file():
        raise ValueError(f"Missing manifest on disk: {manifest_disk}")
    manifest_bytes = manifest_disk.read_bytes()
    if b"\r" in manifest_bytes:
        raise ValueError(f"CR/CRLF byte detected in {manifest_disk}")
    if sha256_lf_bytes(manifest_bytes) != manifest_sha:
        raise ValueError("Manifest SHA-256 mismatch against M1b swarm receipt")

    packets = data.get("packets")
    if (
        not isinstance(packets, list)
        or len(packets) != 3
        or data.get("packet_count") != 3
        or data.get("verified_count") != 3
    ):
        raise ValueError("M1b swarm receipt must contain 3/3 VERIFIED packets")

    expected_packets = (
        ("01_proposer_fugu_ultra", "fugu", "fugu-ultra"),
        ("02_opponent_openai_frontier", "openai", "gpt-6.2-sol"),
        ("03_hygiene_gpt54_mini", "openai", "gpt-5.4-mini"),
    )
    hex64 = re.compile(r"[0-9a-f]{64}")
    for (exp_id, exp_prov, exp_model), pkt in zip(expected_packets, packets, strict=True):
        if not isinstance(pkt, dict):
            raise ValueError("Malformed packet record in M1b swarm receipt")
        if (
            pkt.get("packet_id") != exp_id
            or pkt.get("provider") != exp_prov
            or pkt.get("model") != exp_model
            or pkt.get("status") != "VERIFIED"
        ):
            raise ValueError(f"Packet {exp_id} failed provider/model/status verification")
        resp_id = pkt.get("response_id")
        if not isinstance(resp_id, str) or not resp_id.strip() or resp_id == "ERROR_NO_RESPONSE_ID":
            raise ValueError(f"Packet {exp_id} missing valid provider response_id")
        attempts = pkt.get("attempts")
        if not isinstance(attempts, list) or not attempts:
            raise ValueError(f"Packet {exp_id} missing attempts array")
        for att in attempts:
            if not isinstance(att, dict):
                raise ValueError(f"Packet {exp_id} has non-object attempt")
            for rel_key, sha_key in (
                ("prompt_relpath", "prompt_sha256"),
                ("raw_output_relpath", "raw_output_sha256"),
                ("response_relpath", "response_sha256"),
            ):
                rel_val = att.get(rel_key)
                sha_val = att.get(sha_key)
                if not isinstance(rel_val, str) or not isinstance(sha_val, str) or not hex64.fullmatch(sha_val):
                    raise ValueError(f"Invalid {rel_key}/{sha_key} on {exp_id}")
                disk_file = repo_root / rel_val
                if disk_file.is_file():
                    disk_raw = disk_file.read_bytes()
                    if b"\r" in disk_raw:
                        raise ValueError(f"CRLF detected in local run artifact {rel_val}")
                    if hashlib.sha256(disk_raw).hexdigest() != sha_val:
                        raise ValueError(f"SHA-256 mismatch on local run artifact {rel_val}")
                elif require_local_artifacts:
                    raise FileNotFoundError(f"Required local run artifact missing on disk: {rel_val}")

    return {
        "campaign": data["campaign"],
        "packet_count": data["packet_count"],
        "verified_count": data["verified_count"],
        "manifest_sha256": manifest_sha,
        "receipt_sha256": hashlib.sha256(raw_bytes).hexdigest(),
    }


def build_audit_summary() -> dict[str, object]:
    return {
        "fin3_and_bool_pair_splits": audit_fin3_and_bool_pair_splits(),
        "two_look_rim_junction_and_c_rim_fresh": (
            audit_two_look_rim_junction_and_c_rim_fresh()
        ),
        "um02_vs_der16412_homeostat": audit_um02_vs_der16412_homeostat(),
        "dark_copy_product_parity": audit_dark_copy_product_parity(),
    }


class ContinuingCorrectionAuditTests(unittest.TestCase):
    """Deterministic functional, AST, mutant, and receipt-custody tests for Slice M1b."""

    def test_zero_non_exact_ast_gate(self) -> None:
        forbidden_ids = {
            "fl" + "oat",
            "com" + "plex",
            "ev" + "al",
            "ex" + "ec",
            "get" + "attr",
            "__imp" + "ort__",
        }
        source = SCRIPT_PATH.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(SCRIPT_PATH))
        gate_spans = [
            (m.lineno, m.end_lineno or m.lineno)
            for m in ast.walk(tree)
            if isinstance(m, ast.FunctionDef) and m.name == "test_zero_non_exact_ast_gate"
        ]
        for node in ast.walk(tree):
            lineno = node.lineno if hasattr(node, "lineno") else -1
            if any(lo <= lineno <= hi for lo, hi in gate_spans):
                continue
            if isinstance(node, ast.Constant):
                self.assertNotIn(type(node.value).__name__, ("fl" + "oat", "com" + "plex"))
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

    def test_fin3_obstruction_and_bool_pair_four_to_two_split(self) -> None:
        res = audit_fin3_and_bool_pair_splits()
        self.assertEqual(res["fin3_total_maps"], 27)
        self.assertEqual(res["fin3_fpf_maps"], 8)
        self.assertEqual(res["fin3_involution_maps"], 4)
        self.assertEqual(res["fin3_fpf_involution_maps"], 0)
        self.assertEqual(res["fin3_fpf_involution_ratio_over_fpf"], "0")
        self.assertEqual(res["fin3_fpf_involution_ratio_over_all"], "0")
        self.assertEqual(res["path_fill_equivariant_fin3_maps"], 0)
        self.assertEqual(res["fin3_bool_splits_total"], 8)
        self.assertEqual(res["fin3_three_cycle_equivariant_bool_counts"], [0, 0])
        self.assertEqual(
            res["small_carrier_disjoint_split_counts"],
            {"Fin_0": 0, "Fin_1": 0, "Fin_2": 0, "Fin_3": 0},
        )
        self.assertEqual(res["bool_pair_total_maps"], 256)
        self.assertEqual(res["bool_pair_equivariant_maps"], 16)
        self.assertEqual(res["bool_pair_bijective_disjoint_maps"], 8)
        self.assertEqual(res["bool_pair_four_to_two_orbit_maps"], 8)
        self.assertEqual(res["pole_to_bool_total_maps"], 16)
        self.assertEqual(res["pole_to_bool_equivariant_maps"], 4)
        self.assertEqual(res["pole_to_bool_anchored_maps"], 2)
        self.assertTrue(res["anchored_matches_explicit_return_bit"])
        self.assertTrue(res["look2_flip_swaps_return_bit"])

    def test_two_look_rim_junction_and_c_rim_fresh_controls(self) -> None:
        res = audit_two_look_rim_junction_and_c_rim_fresh()
        self.assertTrue(res["path_and_fresh_locally_distinct"])
        self.assertTrue(res["fixed_verdict_observations_identical"])
        self.assertEqual(res["touch_labels_path_vs_fresh"], [True, False])
        self.assertEqual(res["uncarried_classifier_win_rates"], ["1/2", "1/2"])
        self.assertEqual(res["carried_locus_win_rate"], "1")
        self.assertEqual(res["c_rim_fresh_factorial_cells"], 16)
        self.assertTrue(res["posture_recoil_zero_effect"])
        self.assertTrue(res["occluded_replay_zero_revision"])
        self.assertEqual(res["live_haloed_revision_cells"], 2)
        self.assertEqual(res["live_keep_first_cells"], 4)

    def test_um02_continuing_correction_vs_der16412_homeostat(self) -> None:
        res = audit_um02_vs_der16412_homeostat()
        self.assertEqual(res["policy_filter_16_4_2_1"], [16, 4, 2, 1])
        self.assertEqual(res["gate_blind_static_max_regime_ratio"], "1/3")
        self.assertEqual(res["closed_loop_two_probe_regime_ratio"], "1")
        self.assertTrue(res["der16412_distinct_absorbing_halt_sims"])
        self.assertTrue(res["der16412_absorbing_sims_commute_all_events"])

    def test_self_audit_unrepaired_faultz_and_repair_from_audit_varied_warrant(
        self,
    ) -> None:
        res = audit_um02_vs_der16412_homeostat()
        self.assertTrue(res["self_audit_identifies_faultz_without_repair"])
        self.assertEqual(res["varied_warrant_grid_trials"], 24)
        self.assertEqual(res["always_direct_varied_warrant_ratio"], "1/2")
        self.assertEqual(res["unrepaired_self_audit_varied_warrant_ratio"], "1/2")
        self.assertEqual(res["audit_blind_repair_max_varied_warrant_ratio"], "2/3")
        self.assertEqual(res["repaired_after_audit_varied_warrant_ratio"], "1")

        # Also check U x Bool trace parity across audit -> repairFromAudit schedules
        for rho in GATE_MODES:
            for target_pol in BOOLS:
                init_st = ("active", rho, MODE_DIRECT)

                def step_audit_repair(
                    pol: bool, st: tuple[str, str, str]
                ) -> tuple[str, str, str]:
                    return repair_from_audit(
                        pol, step_continuing_controller(("selfAudit", None), st)
                    )

                def readout_row(st: tuple[str, str, str]) -> tuple[bool, ...]:
                    return tuple(eval_gate_mode(st[1], x, z) for x, z in POLES_BOOL)

                base = run_trace(
                    step_audit_repair, readout_row, (target_pol,), init_st
                )
                dark = run_trace(
                    lambda p, ub: (step_audit_repair(p, ub[0]), ub[1]),
                    lambda ub: readout_row(ub[0]),
                    (target_pol,),
                    (init_st, False),
                )
                lit = run_trace(
                    lambda p, ub: (step_audit_repair(p, ub[0]), ub[1]),
                    lambda ub: readout_row(ub[0]),
                    (target_pol,),
                    (init_st, True),
                )
                self.assertEqual(dark, base)
                self.assertEqual(lit, base)

    def test_dark_copy_product_trace_parity(self) -> None:
        res = audit_dark_copy_product_parity()
        self.assertEqual(res["rim_two_step_schedules_checked"], 48)
        self.assertTrue(res["rim_all_dark_lit_traces_equal"])
        self.assertTrue(res["rim_bit_coupled_all_differ"])
        self.assertEqual(res["controller_state_sequence_pairs_checked"], 1500)
        self.assertTrue(res["controller_all_dark_lit_traces_equal"])

    def test_semantic_mutants_rejected(self) -> None:
        # Mutant 1: Candidate Fin 3 map (1, 0, 2) is an involution, yet fixes 2 (not FPF);
        # candidate (1, 2, 0) is FPF, yet not an involution. Both must be rejected.
        for candidate in ((1, 0, 2), (1, 2, 0)):
            is_fpf_inv = all(candidate[x] != x for x in FIN3) and all(
                candidate[candidate[x]] == x for x in FIN3
            )
            self.assertFalse(is_fpf_inv)

        # Mutant 2: Implicitly hardcoding ret=False misses the valid anchored 4->2 splitter
        # produced by independent Look-2 pole exchange.
        flipped_from_false = {
            p: split_with_return(False)[look2_pole_flip(p)] for p in POLES_BOOL
        }
        self.assertTrue(is_end_exchange_equivariant(lambda b: not b, flipped_from_false))
        self.assertEqual(flipped_from_false[(False, False)], False)
        self.assertNotEqual(flipped_from_false, split_with_return(False))
        self.assertEqual(flipped_from_false, split_with_return(True))

        # Mutant 3: Smuggling cross-look equality into LocalQuestion destroys reading parity.
        path_fill = {(False, False): 0, (False, True): 1, (True, False): 1, (True, True): 2}
        fresh_fill = {p: p for p in POLES_BOOL}
        smuggled_path = path_fill[(False, True)] == path_fill[(True, False)]
        smuggled_fresh = fresh_fill[(False, True)] == fresh_fill[(True, False)]
        self.assertNotEqual(smuggled_path, smuggled_fresh)

        # Mutant 4: Conflating motor recoil with lexical "glowed" -> "haloed" revision (AB-PHEN-01).
        def mutant_motor_conflated_step(
            access_live: bool, posture_shift: bool, state: tuple[str, str, bool]
        ) -> tuple[str, str, bool]:
            if access_live or posture_shift:
                return (state[0], "haloed", True)
            return state

        init_s = ("glowed", "glowed", False)
        self.assertNotEqual(
            mutant_motor_conflated_step(False, False, init_s),
            mutant_motor_conflated_step(False, True, init_s),
        )

        # Mutant 5: Open-loop command-ID copier fails on unannounced gate faults {inverted, faultZ}.
        announced = MODE_DIRECT
        fault_hits = sum(
            1
            for actual in (MODE_INVERTED, MODE_FAULT_Z)
            if tuple(eval_gate_mode(announced, x, z) for x, z in POLES_BOOL)
            == tuple(eval_gate_mode(actual, x, z) for x, z in POLES_BOOL)
        )
        self.assertEqual(fault_hits, 0)

        # Mutant 6: Non-product readout coupling leaks dark-copy bit.
        coupled_0 = run_trace(
            lambda _i, ub: ub, lambda ub: ub[1], (None,), (init_s, False)
        )
        coupled_1 = run_trace(
            lambda _i, ub: ub, lambda ub: ub[1], (None,), (init_s, True)
        )
        self.assertNotEqual(coupled_0, coupled_1)

    def test_m1b_swarm_receipt_custody_offline(self) -> None:
        summary = verify_m1b_swarm_receipt_offline(M1B_SWARM_RECEIPT_PATH, REPO_ROOT)
        self.assertEqual(summary["campaign"], "m1b_twolook_junction")
        self.assertEqual(summary["verified_count"], 3)

        original = json.loads(M1B_SWARM_RECEIPT_PATH.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            man_rel = Path(original["manifest_relpath"])
            man_dst = tmp_root / man_rel
            man_dst.parent.mkdir(parents=True, exist_ok=True)
            man_dst.write_bytes((REPO_ROOT / man_rel).read_bytes())
            rec_dst = tmp_root / "swarm_receipt.json"

            def write_and_verify(obj: dict[str, object]) -> dict[str, object]:
                rec_dst.write_bytes(
                    (json.dumps(obj, indent=2) + "\n").encode("utf-8")
                )
                return verify_m1b_swarm_receipt_offline(rec_dst, tmp_root)

            self.assertEqual(write_and_verify(original)["packet_count"], 3)

            for kind in ("bad_manifest_sha", "unverified_pkt", "secret_leak", "crlf"):
                mutated = json.loads(json.dumps(original))
                if kind == "bad_manifest_sha":
                    mutated["manifest_sha256"] = "0" * 64
                    with self.assertRaises(ValueError):
                        write_and_verify(mutated)
                elif kind == "unverified_pkt":
                    mutated["packets"][0]["status"] = "FAILED_VERIFICATION"
                    with self.assertRaises(ValueError):
                        write_and_verify(mutated)
                elif kind == "secret_leak":
                    mutated["packets"][0]["response_id"] = "sk-abcdefghijklmnop1234"
                    with self.assertRaises(ValueError):
                        write_and_verify(mutated)
                else:
                    rec_dst.write_bytes(
                        (json.dumps(mutated, indent=2) + "\r\n").encode("utf-8")
                    )
                    with self.assertRaises(ValueError):
                        verify_m1b_swarm_receipt_offline(rec_dst, tmp_root)


class ContinuingCorrectionReplayReceiptTests(unittest.TestCase):
    """Replay-only receipt custody tests executed on full suite runs."""

    def test_receipt_file_verifies_on_replay(self) -> None:
        verify_receipt_file(DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_isolated(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            custom_out = Path(tmp) / "custom_m1b_receipt.json"
            write_receipt(custom_out)
            verify_receipt_file(custom_out)


def verify_receipt_file(receipt_path: Path = DEFAULT_RECEIPT_PATH) -> dict[str, object]:
    if not receipt_path.is_file():
        raise ValueError(f"Missing M1b audit receipt: {receipt_path}")
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR/CRLF byte detected in {receipt_path}")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if (
        payload.get("AuthorityEffect") != "None"
        or payload.get("schema") != "omega_codex.chalmers.continuing_correction_audit.v1"
        or payload.get("status") != "PASS"
        or payload.get("arithmetic_domain") != "exact_int_bool_fraction_only"
        or payload.get("zero_non_exact_ast_verified") is not True
    ):
        raise ValueError(f"Invalid header/status in {receipt_path}")
    checked_at = payload.get("checked_at_utc")
    if not isinstance(checked_at, str) or not re.fullmatch(
        r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:Z|\+00:00)", checked_at
    ):
        raise ValueError(f"Invalid checked_at_utc in {receipt_path}")
    py_ver = payload.get("python_version")
    if not isinstance(py_ver, str) or not re.fullmatch(
        r"\d+\.\d+\.\d+(?:[a-z0-9.+-]*)", py_ver
    ):
        raise ValueError(f"Invalid python_version in {receipt_path}")
    expected_src_rel = SCRIPT_PATH.relative_to(REPO_ROOT).as_posix()
    expected_cmd = f"py -3.12 {expected_src_rel} -v"
    if payload.get("command") != expected_cmd:
        raise ValueError(f"Command mismatch in {receipt_path}")
    if (
        payload.get("source_path") != expected_src_rel
        or payload.get("source_sha256") != sha256_file(SCRIPT_PATH)
    ):
        raise ValueError(f"Source SHA-256 mismatch in {receipt_path}")
    expected_swarm_rel = M1B_SWARM_RECEIPT_PATH.relative_to(REPO_ROOT).as_posix()
    if payload.get("m1b_swarm_receipt_path") != expected_swarm_rel:
        raise ValueError(f"m1b_swarm_receipt_path mismatch in {receipt_path}")
    swarm_meta = verify_m1b_swarm_receipt_offline(M1B_SWARM_RECEIPT_PATH, REPO_ROOT)
    if payload.get("m1b_swarm_receipt_sha256") != swarm_meta["receipt_sha256"]:
        raise ValueError(f"Swarm receipt SHA-256 mismatch in {receipt_path}")

    gen_names = sorted(
        n for n in dir(ContinuingCorrectionAuditTests) if n.startswith("test_")
    )
    replay_names = sorted(
        n for n in dir(ContinuingCorrectionReplayReceiptTests) if n.startswith("test_")
    )
    gen_run = payload.get("generation_tests_run")
    gen_passed = payload.get("generation_tests_passed")
    if (
        type(gen_run) is not int
        or type(gen_passed) is not int
        or gen_run != len(gen_names)
        or gen_passed != len(gen_names)
        or payload.get("generation_test_names") != gen_names
    ):
        raise ValueError(f"Generation test count mismatch in {receipt_path}")
    replay_meta = payload.get("full_suite_replay")
    if (
        not isinstance(replay_meta, dict)
        or replay_meta.get("executed_during_generation") is not False
        or type(replay_meta.get("replay_only_test_count")) is not int
        or replay_meta.get("replay_only_test_count") != len(replay_names)
        or replay_meta.get("replay_only_test_names") != replay_names
        or type(replay_meta.get("total_test_count")) is not int
        or replay_meta.get("total_test_count") != len(gen_names) + len(replay_names)
    ):
        raise ValueError(f"Invalid full_suite_replay accounting in {receipt_path}")
    post_chk = payload.get("post_write_binding_check")
    if not isinstance(post_chk, dict) or post_chk.get("verified_target_after_write") is not True:
        raise ValueError(f"Missing post_write_binding_check in {receipt_path}")
    expected_summary = json.loads(json.dumps(build_audit_summary()))
    if payload.get("audit_summary") != expected_summary:
        raise ValueError(f"Audit summary mismatch in {receipt_path}")
    return payload


def write_receipt(receipt_path: Path = DEFAULT_RECEIPT_PATH) -> dict[str, object]:
    gen_names = sorted(
        n for n in dir(ContinuingCorrectionAuditTests) if n.startswith("test_")
    )
    replay_names = sorted(
        n for n in dir(ContinuingCorrectionReplayReceiptTests) if n.startswith("test_")
    )
    gen_suite = unittest.TestSuite(
        ContinuingCorrectionAuditTests(n) for n in gen_names
    )
    buf = io.StringIO()
    res = unittest.TextTestRunner(verbosity=0, stream=buf).run(gen_suite)
    if not res.wasSuccessful() or res.skipped or res.testsRun != len(gen_names):
        raise RuntimeError(
            f"M1b generation tests failed before writing receipt:\n{buf.getvalue()}"
        )

    swarm_meta = verify_m1b_swarm_receipt_offline(M1B_SWARM_RECEIPT_PATH, REPO_ROOT)
    payload: dict[str, object] = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.continuing_correction_audit.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "command": "py -3.12 experiments/ana_000_to_chalmers/code/python/continuing_correction_audit.py -v",
        "python_version": platform.python_version(),
        "arithmetic_domain": "exact_int_bool_fraction_only",
        "zero_non_exact_ast_verified": True,
        "source_path": SCRIPT_PATH.relative_to(REPO_ROOT).as_posix(),
        "source_sha256": sha256_file(SCRIPT_PATH),
        "m1b_swarm_receipt_path": M1B_SWARM_RECEIPT_PATH.relative_to(REPO_ROOT).as_posix(),
        "m1b_swarm_receipt_sha256": swarm_meta["receipt_sha256"],
        "generation_tests_run": len(gen_names),
        "generation_tests_passed": len(gen_names),
        "generation_test_names": gen_names,
        "post_write_binding_check": {
            "verified_target_after_write": True,
        },
        "full_suite_replay": {
            "executed_during_generation": False,
            "replay_only_test_count": len(replay_names),
            "replay_only_test_names": replay_names,
            "total_test_count": len(gen_names) + len(replay_names),
        },
        "audit_summary": build_audit_summary(),
    }

    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=receipt_path.parent,
        prefix=f".{receipt_path.name}.",
        suffix=".tmp",
        delete=False,
    ) as tmp_f:
        tmp_f.write(json.dumps(payload, indent=2) + "\n")
        tmp_path = Path(tmp_f.name)
    try:
        verify_receipt_file(tmp_path)
        tmp_path.replace(receipt_path)
        verify_receipt_file(receipt_path)
    finally:
        tmp_path.unlink(missing_ok=True)

    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write-receipt",
        nargs="?",
        const=str(DEFAULT_RECEIPT_PATH),
        default=None,
        help="Write and verify continuing_correction_audit_receipt.json.",
    )
    parser.add_argument(
        "-v", "--verbose", action="store_true", help="Verbose unittest output."
    )
    args = parser.parse_args(argv)

    if args.write_receipt is not None:
        out = Path(str(args.write_receipt).strip()).resolve()
        payload = write_receipt(out)
        print(json.dumps(payload, indent=2))
        return 0

    suite = unittest.TestSuite(
        [
            unittest.defaultTestLoader.loadTestsFromTestCase(
                ContinuingCorrectionAuditTests
            ),
            unittest.defaultTestLoader.loadTestsFromTestCase(
                ContinuingCorrectionReplayReceiptTests
            ),
        ]
    )
    runner = unittest.TextTestRunner(verbosity=2 if args.verbose else 1)
    result = runner.run(suite)
    return 0 if (result.wasSuccessful() and not result.skipped) else 1


if __name__ == "__main__":
    raise SystemExit(main())

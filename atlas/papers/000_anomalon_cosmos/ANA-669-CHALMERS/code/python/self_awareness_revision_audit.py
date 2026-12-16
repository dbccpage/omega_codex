"""Exact zero-float verifier for Dossier Secs. 4-7 & 10, Reflective Self-Identification,
Chalmers Strict Mirroring (SM), Proposition 2 dark-copy invariance, NT bijection pushforward,
and N2 (FiniteCorrespondenceGate) non-collapse witnesses.

Arithmetic discipline: ONLY Python ints, booleans, strings, tuples, and fractions.Fraction.
Run tests:
    py -3.12 experiments/ana_000_to_chalmers/code/python/self_awareness_revision_audit.py -v
Emit receipt:
    py -3.12 experiments/ana_000_to_chalmers/code/python/self_awareness_revision_audit.py --write-receipt experiments/ana_000_to_chalmers/evidence/self_awareness_revision_audit_receipt.json
"""

from __future__ import annotations

import argparse
import ast
import contextlib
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
from itertools import permutations, product
from pathlib import Path

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)

PACKETS_4: tuple[tuple[int, int], ...] = ((0, 0), (0, 1), (1, 0), (1, 1))
PACKETS_8: tuple[tuple[int, int, int], ...] = tuple(product((0, 1), repeat=3))

RULE_DIRECT = 0
RULE_INVERTED = 1
RULE_FAULT_Z = 2
RULE_NAMES = {
    RULE_DIRECT: "DIRECT_X",
    RULE_INVERTED: "INVERTED_NOT_X",
    RULE_FAULT_Z: "FAULT_COPY_Z",
}


def ceil_log2_int(n: int) -> int:
    """Exact integer ceiling of log2(n) for positive integer state/entry counts."""
    if not isinstance(n, int) or isinstance(n, bool) or n <= 0:
        raise ValueError(f"Expected positive int, got {n!r}")
    bits = 0
    cap = 1
    while cap < n:
        bits += 1
        cap *= 2
    return bits


def rewrite_relevant(packet: tuple[int, int]) -> tuple[int, int]:
    x, z = packet
    return (1 - x, z)


def rewrite_irrelevant(packet: tuple[int, int]) -> tuple[int, int]:
    x, z = packet
    return (x, 1 - z)


def eval_policy_4(policy_bits: tuple[int, int, int, int], packet: tuple[int, int]) -> int:
    idx = 2 * packet[0] + packet[1]
    return policy_bits[idx]


def apply_rule_gate(rule_id: int, x: int, z: int) -> int:
    if rule_id == RULE_DIRECT:
        return x
    if rule_id == RULE_INVERTED:
        return 1 - x
    if rule_id == RULE_FAULT_Z:
        return z
    raise ValueError(f"Unknown rule_id: {rule_id}")


def classify_gate_by_internal_probe(rule_id: int) -> int:
    """Internal self-probe over the 4 local packet witnesses (0,0), (0,1), (1,0), (1,1)."""
    v00 = apply_rule_gate(rule_id, 0, 0)
    v01 = apply_rule_gate(rule_id, 0, 1)
    v10 = apply_rule_gate(rule_id, 1, 0)
    v11 = apply_rule_gate(rule_id, 1, 1)
    if v00 != v01 or v10 != v11:
        return RULE_FAULT_Z
    if (v00, v10) == (0, 1):
        return RULE_DIRECT
    if (v00, v10) == (1, 0):
        return RULE_INVERTED
    return RULE_FAULT_Z


# ---------------------------------------------------------------------------
# 1. Four-packet policy census (16 -> 4 -> 2 -> 1) and static 4-entry mimic
# ---------------------------------------------------------------------------


def audit_four_packet_census() -> dict[str, object]:
    all_policies = tuple(product((0, 1), repeat=4))
    responsive = tuple(
        pol
        for pol in all_policies
        if all(
            eval_policy_4(pol, rewrite_relevant(p)) == 1 - eval_policy_4(pol, p)
            for p in PACKETS_4
        )
    )
    invariant = tuple(
        pol
        for pol in responsive
        if all(
            eval_policy_4(pol, rewrite_irrelevant(p)) == eval_policy_4(pol, p)
            for p in PACKETS_4
        )
    )
    anchored = tuple(pol for pol in invariant if eval_policy_4(pol, (0, 0)) == 0)

    warranted_policy = (0, 0, 1, 1)
    blind_flag_copier = tuple(z for _x, z in PACKETS_4)
    xor_toggle_mimic = tuple(x ^ z for x, z in PACKETS_4)
    inverted_anchor_mimic = (1, 1, 0, 0)

    static_lookup_table: dict[tuple[int, int], int] = {
        (0, 0): 0,
        (0, 1): 0,
        (1, 0): 1,
        (1, 1): 1,
    }
    lookup_matches_all_4 = all(
        static_lookup_table[p] == eval_policy_4(warranted_policy, p) for p in PACKETS_4
    )

    return {
        "counts": (len(all_policies), len(responsive), len(invariant), len(anchored)),
        "unique_anchored_policy": anchored[0],
        "matches_f_eq_x": anchored == (warranted_policy,),
        "blind_copier_bits": blind_flag_copier,
        "blind_copier_rejected_at_responsiveness": blind_flag_copier not in responsive,
        "xor_toggle_in_responsive_only": (
            xor_toggle_mimic in responsive and xor_toggle_mimic not in invariant
        ),
        "inverted_anchor_in_invariant_only": (
            inverted_anchor_mimic in invariant and inverted_anchor_mimic not in anchored
        ),
        "static_lookup_mimic": {
            "states": 1,
            "state_bits": ceil_log2_int(1),
            "table_entries": len(static_lookup_table),
            "output_bits": len(static_lookup_table) * 1,
            "matches_static_4_packet_table": lookup_matches_all_4,
        },
    }


# ---------------------------------------------------------------------------
# 2. Eight-packet L7 retention counts (2, 4, 8) and decision-law exact checks
# ---------------------------------------------------------------------------


def parity3(pkt: tuple[int, int, int]) -> int:
    return pkt[0] ^ pkt[1] ^ pkt[2]


def reset_coord(pkt: tuple[int, int, int], coord: int) -> tuple[int, int, int]:
    lst = list(pkt)
    lst[coord] = 0
    return (lst[0], lst[1], lst[2])


def apply_reset_word(pkt: tuple[int, int, int], word: tuple[int, ...]) -> tuple[int, int, int]:
    cur = pkt
    for c in word:
        cur = reset_coord(cur, c)
    return cur


def audit_eight_packet_retention_and_decision_law() -> dict[str, object]:
    # Generate all words up to length 4 over each reset menu to confirm closure under composition
    words_none: tuple[tuple[int, ...], ...] = ((),)
    words_p0: tuple[tuple[int, ...], ...] = ((), (0,), (0, 0), (0, 0, 0))
    words_all: list[tuple[int, ...]] = [()]
    for length in (1, 2, 3):
        words_all.extend(product((0, 1, 2), repeat=length))

    sig_none = {tuple(parity3(apply_reset_word(x, w)) for w in words_none) for x in PACKETS_8}
    sig_p0 = {tuple(parity3(apply_reset_word(x, w)) for w in words_p0) for x in PACKETS_8}
    sig_single = {
        (parity3(x), parity3(reset_coord(x, 0)), parity3(reset_coord(x, 1)), parity3(reset_coord(x, 2)))
        for x in PACKETS_8
    }
    sig_all_words = {tuple(parity3(apply_reset_word(x, w)) for w in words_all) for x in PACKETS_8}

    # Explicit collision pair for current-recommendation-only (1-bit) memory on reset p:=0
    x_a = (0, 0, 0)
    x_b = (1, 1, 0)
    collision_before_p0 = parity3(x_a) == parity3(x_b) == 0
    diverges_after_p0 = (
        parity3(reset_coord(x_a, 0)) == 0 and parity3(reset_coord(x_b, 0)) == 1
    )

    # Constructive 4-state (2-bit) encoder m(p,g,c) = (q, g^c) commuting with reset_p
    def enc_4state(x: tuple[int, int, int]) -> tuple[int, int]:
        return (parity3(x), x[1] ^ x[2])

    def upd_4state_p0(state: tuple[int, int]) -> tuple[int, int]:
        _q, gc = state
        return (gc, gc)

    commutes_4state = all(
        enc_4state(reset_coord(x, 0)) == upd_4state_p0(enc_4state(x))
        and enc_4state(x)[0] == parity3(x)
        for x in PACKETS_8
    )

    # Exhaustive check that no k-state deterministic encoder (k < 4 for reset_p, k < 8 for all resets)
    # can separate all distinct future-readout equivalence classes (pigeonhole / Myhill-Nerode)
    min_states_none = len(sig_none)
    min_states_p0 = len(sig_p0)
    min_states_all = len(sig_all_words)

    # Decision-linked conditional law P(D=J) = (1 + v*C)/2 and 48 missing-bit controls
    vis = Fraction(9, 10)
    opt_prob = Fraction(9, 10)
    accuracy = ZERO
    policy_corr = ZERO
    for p, g, c in PACKETS_8:
        ideal_sgn = 1 - 2 * (p ^ g ^ c)
        for d in (-1, 1):
            pd = opt_prob if d == ideal_sgn else (ONE - opt_prob)
            policy_corr += Fraction(1, 8) * pd * d * ideal_sgn
            for k in (-1, 1):
                pk = (ONE + vis * k * (1 - 2 * (p ^ g))) * HALF
                if d == (1 - 2 * c) * k:
                    accuracy += Fraction(1, 8) * pd * pk

    dephased_acc = ZERO
    for p, g, c in PACKETS_8:
        ideal_sgn = 1 - 2 * (p ^ g ^ c)
        for d in (-1, 1):
            pd = opt_prob if d == ideal_sgn else (ONE - opt_prob)
            for k in (-1, 1):
                pk = HALF
                if d == (1 - 2 * c) * k:
                    dephased_acc += Fraction(1, 8) * pd * pk

    missing_bit_all_half = True
    missing_bit_policies_checked = 0
    for omitted in range(3):
        for table in product((-1, 1), repeat=4):
            missing_bit_policies_checked += 1
            acc = ZERO
            for x in PACKETS_8:
                visible = tuple(x[i] for i in range(3) if i != omitted)
                d = table[2 * visible[0] + visible[1]]
                acc += Fraction(1, 8) * (ONE + vis * d * (1 - 2 * parity3(x))) * HALF
            if acc != HALF:
                missing_bit_all_half = False

    return {
        "signature_counts": (min_states_none, min_states_p0, min_states_all),
        "single_reset_matches_word_closure": len(sig_single) == len(sig_all_words) == 8,
        "bit_widths": (
            ceil_log2_int(min_states_none),
            ceil_log2_int(min_states_p0),
            ceil_log2_int(min_states_all),
        ),
        "p0_collision_witness": {
            "x_a": x_a,
            "x_b": x_b,
            "same_present_q": collision_before_p0,
            "diverges_after_p0": diverges_after_p0,
        },
        "constructive_4state_encoder_commutes": commutes_4state,
        "decision_law": {
            "v": str(vis),
            "C": str(policy_corr),
            "accuracy": str(accuracy),
            "formula_value": str((ONE + vis * policy_corr) * HALF),
            "exact_43_50": accuracy == Fraction(43, 50) and accuracy == (ONE + vis * policy_corr) * HALF,
            "dephased_v0_accuracy": str(dephased_acc),
            "missing_bit_policies_checked": missing_bit_policies_checked,
            "missing_bit_all_equal_half": missing_bit_all_half,
        },
    }


# ---------------------------------------------------------------------------
# 3. Six-Rung Self-Awareness Ladder + Reflective Self-Identification vs Mimics
# ---------------------------------------------------------------------------

# Input alphabet Sigma_6 (12 symbols total):
#   ("EVAL", x, z)              for x, z in {0, 1}          -> 4 symbols
#   ("WARRANT", v_at_x1, auth)  for v_at_x1, auth in {0, 1} -> 4 symbols
#   ("PERTURB", target_rule)    for target_rule in {0,1,2}  -> 3 symbols
#   ("SELF_AUDIT",)                                         -> 1 symbol
SIGMA_6: tuple[tuple[object, ...], ...] = (
    tuple(("EVAL", x, z) for x, z in PACKETS_4)
    + tuple(("WARRANT", v, auth) for v, auth in PACKETS_4)
    + tuple(("PERTURB", r) for r in (RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z))
    + (("SELF_AUDIT",),)
)


class FiniteMealySystem:
    """Explicit finite-state Mealy transducer with exact state/transition/bit accounting."""

    def __init__(
        self,
        name: str,
        states: tuple[object, ...],
        initial_state: object,
        step_fn,
        output_bits_per_eval: int = 3,
    ) -> None:
        self.name = name
        self.states = states
        self.initial_state = initial_state
        self.transitions: dict[tuple[object, tuple[object, ...]], tuple[object, tuple[int, int] | None]] = {}
        for s in states:
            for sym in SIGMA_6:
                ns, out = step_fn(s, sym)
                if ns not in states:
                    raise ValueError(f"{name}: transition from {s} on {sym} left declared state set -> {ns}")
                self.transitions[(s, sym)] = (ns, out)
        self.output_bits_per_eval = output_bits_per_eval

    def size_metrics(self) -> dict[str, int]:
        n_states = len(self.states)
        s_bits = ceil_log2_int(n_states)
        n_trans = len(self.transitions)
        # Each transition stores next-state index (s_bits) plus output bits on EVAL transitions
        eval_trans = n_states * 4
        total_bits = n_trans * s_bits + eval_trans * self.output_bits_per_eval
        return {
            "states": n_states,
            "state_bits": s_bits,
            "alphabet_size": len(SIGMA_6),
            "transitions": n_trans,
            "table_bits": total_bits,
        }

    def run(self, trace: tuple[tuple[object, ...], ...]) -> tuple[object, list[tuple[int, int] | None]]:
        cur = self.initial_state
        outputs: list[tuple[int, int] | None] = []
        for sym in trace:
            cur, out = self.transitions[(cur, sym)]
            outputs.append(out)
        return cur, outputs


def build_reflective_and_mimic_systems() -> dict[str, FiniteMealySystem]:
    # System R: Closed-loop Witness-Sensitive Revision + Reflective Self-Identification
    # State = (active_rule, self_tag) in {0,1,2} x {0,1,2} (9 states, 4 state bits, 108 transitions)
    refl_states = tuple(product((RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z), repeat=2))

    def step_reflective(state: tuple[int, int], sym: tuple[object, ...]):
        rho, self_tag = state
        kind = sym[0]
        if kind == "EVAL":
            _, x, z = sym
            return state, (apply_rule_gate(rho, int(x), int(z)), self_tag)
        if kind == "WARRANT":
            _, v_at_x1, auth = sym
            if int(auth) == 1:
                new_rho = RULE_DIRECT if int(v_at_x1) == 1 else RULE_INVERTED
                new_tag = classify_gate_by_internal_probe(new_rho)
                return (new_rho, new_tag), None
            return state, None
        if kind == "PERTURB":
            _, target_rho = sym
            return (int(target_rho), self_tag), None
        if kind == "SELF_AUDIT":
            verified_tag = classify_gate_by_internal_probe(rho)
            return (rho, verified_tag), None
        raise ValueError(f"Unknown symbol: {sym}")

    # Defeating Mimic (i): Static 4-Entry Lookup Mimic (1 state, 0 state bits, 12 transitions)
    def step_static_lookup(state: int, sym: tuple[object, ...]):
        if sym[0] == "EVAL":
            _, x, _z = sym
            return 0, (int(x), RULE_DIRECT)
        return 0, None

    # Defeating Mimic (ii-a): Shallow Parallel Self-Tag Mimic (6 states, 3 state bits, 72 transitions)
    # Updates (rho, cached_tag) together on external WARRANT(auth=1), so it passes Rungs 1-5 and
    # emits valid self-description tokens on unperturbed traces, yet SELF_AUDIT is open-loop (does not
    # probe its own gate after counterfactual PERTURB).
    shallow_states = tuple(product((RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z), (RULE_DIRECT, RULE_INVERTED)))

    def step_shallow_tag(state: tuple[int, int], sym: tuple[object, ...]):
        rho, cached_tag = state
        kind = sym[0]
        if kind == "EVAL":
            _, x, z = sym
            return state, (apply_rule_gate(rho, int(x), int(z)), cached_tag)
        if kind == "WARRANT":
            _, v_at_x1, auth = sym
            if int(auth) == 1:
                new_rho = RULE_DIRECT if int(v_at_x1) == 1 else RULE_INVERTED
                return (new_rho, new_rho), None
            return state, None
        if kind == "PERTURB":
            _, target_rho = sym
            return (int(target_rho), cached_tag), None
        if kind == "SELF_AUDIT":
            # Open-loop self-tag: repeats cached_tag without probing active gate rho
            return state, None
        raise ValueError(f"Unknown symbol: {sym}")

    # Defeating Mimic (ii-b): Cosmetic Verbal Flag-Copier Mimic (2 states, 1 state bit, 24 transitions)
    # Copies external rule tag into verbal self-tag while keeping enacted action gate fixed at DIRECT.
    def step_cosmetic_copier(cached_tag: int, sym: tuple[object, ...]):
        kind = sym[0]
        if kind == "EVAL":
            _, x, _z = sym
            return cached_tag, (int(x), cached_tag)
        if kind == "WARRANT":
            _, v_at_x1, auth = sym
            if int(auth) == 1:
                return (RULE_DIRECT if int(v_at_x1) == 1 else RULE_INVERTED), None
            return cached_tag, None
        return cached_tag, None

    # Defeating Mimic (iii): Named-Perturbation Command-ID Copier (9 states, 4 state bits, 108 transitions)
    # Never probes its own gate; instead stores the announced rule ID from WARRANT/PERTURB and copies
    # that stored ID into self_tag on SELF_AUDIT (Review 2 P2 #5: reproduces all 108 named transitions).
    def step_command_id_copier(state: tuple[int, int], sym: tuple[object, ...]):
        stored_cmd_id, self_tag = state
        kind = sym[0]
        if kind == "EVAL":
            _, x, z = sym
            return state, (apply_rule_gate(stored_cmd_id, int(x), int(z)), self_tag)
        if kind == "WARRANT":
            _, v_at_x1, auth = sym
            if int(auth) == 1:
                cmd_id = RULE_DIRECT if int(v_at_x1) == 1 else RULE_INVERTED
                return (cmd_id, cmd_id), None
            return state, None
        if kind == "PERTURB":
            _, target_rho = sym
            return (int(target_rho), self_tag), None
        if kind == "SELF_AUDIT":
            # Copies stored_cmd_id without calling classify_gate_by_internal_probe!
            return (stored_cmd_id, stored_cmd_id), None
        raise ValueError(f"Unknown symbol: {sym}")

    return {
        "reflective_system": FiniteMealySystem(
            "M_refl_closed_loop", refl_states, (RULE_DIRECT, RULE_DIRECT), step_reflective
        ),
        "mimic_i_static_lookup": FiniteMealySystem(
            "M_static_lookup", (0,), 0, step_static_lookup
        ),
        "mimic_iia_shallow_parallel_tag": FiniteMealySystem(
            "M_shallow_parallel_tag", shallow_states, (RULE_DIRECT, RULE_DIRECT), step_shallow_tag
        ),
        "mimic_iib_cosmetic_verbal_copier": FiniteMealySystem(
            "M_cosmetic_verbal_copier", (RULE_DIRECT, RULE_INVERTED), RULE_DIRECT, step_cosmetic_copier
        ),
        "mimic_iii_command_id_copier": FiniteMealySystem(
            "M_command_id_copier", refl_states, (RULE_DIRECT, RULE_DIRECT), step_command_id_copier
        ),
    }


def audit_reflective_and_learning_ladder() -> dict[str, object]:
    systems = build_reflective_and_mimic_systems()
    m_refl = systems["reflective_system"]

    # Check A: Baseline static 4-packet test — ALL 4 systems agree 100%!
    baseline_trace = tuple(("EVAL", x, z) for x, z in PACKETS_4)
    expected_baseline = [(x, RULE_DIRECT) for x, _z in PACKETS_4]
    baseline_pass = {
        key: sys_obj.run(baseline_trace)[1] == expected_baseline
        for key, sys_obj in systems.items()
    }

    # Check B: Unauthenticated noise invariance (auth=0) — none of the 4 systems flips on chatter
    noise_trace = (("WARRANT", 0, 0),) + baseline_trace
    noise_pass = {
        key: sys_obj.run(noise_trace)[1][1:] == expected_baseline
        for key, sys_obj in systems.items()
    }

    # Check C: Held-out warrant-rule update under access restriction (auth=1 switches to INVERTED,
    # calibration receipt occluded during subsequent EVAL queries)
    warrant_invert_trace = (("WARRANT", 0, 1),) + baseline_trace
    expected_inverted = [(1 - x, RULE_INVERTED) for x, _z in PACKETS_4]
    warrant_results: dict[str, dict[str, object]] = {}
    for key, sys_obj in systems.items():
        outs = sys_obj.run(warrant_invert_trace)[1][1:]
        act_hits = sum(1 for out, exp in zip(outs, expected_inverted) if out[0] == exp[0])
        tag_hits = sum(1 for out, exp in zip(outs, expected_inverted) if out[1] == exp[1])
        self_consistent = all(
            apply_rule_gate(out[1], x, z) == out[0]
            for out, (x, z) in zip(outs, PACKETS_4)
        )
        warrant_results[key] = {
            "action_accuracy": str(Fraction(act_hits, 4)),
            "tag_accuracy": str(Fraction(tag_hits, 4)),
            "enacted_matches_declared_tag": self_consistent,
        }

    # Check D: Counterfactual perturbation of own revision rule + SELF_AUDIT across all 9
    # (pre_tag, perturbed_rule) combinations, plus strict rule-changing perturbations after WARRANT
    perturb_audit_scores: dict[str, Fraction] = {}
    rule_changing_perturb_scores: dict[str, Fraction] = {}
    for key, sys_obj in systems.items():
        consistent_cases = 0
        total_cases = 0
        for init_target in (RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z):
            for pert_target in (RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z):
                total_cases += 1
                prefix = (
                    ("PERTURB", init_target),
                    ("SELF_AUDIT",),
                    ("PERTURB", pert_target),
                    ("SELF_AUDIT",),
                )
                outs = sys_obj.run(prefix + baseline_trace)[1][4:]
                enacted_ok = all(
                    out[0] == apply_rule_gate(pert_target, x, z)
                    for out, (x, z) in zip(outs, PACKETS_4)
                )
                declared_ok = all(
                    apply_rule_gate(out[1], x, z) == out[0]
                    for out, (x, z) in zip(outs, PACKETS_4)
                )
                if enacted_ok and declared_ok:
                    consistent_cases += 1
        perturb_audit_scores[key] = Fraction(consistent_cases, total_cases)

        changed_hits = 0
        changed_tot = 0
        for v_cal, pre_rho in ((1, RULE_DIRECT), (0, RULE_INVERTED)):
            for pert_target in (RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z):
                if pert_target == pre_rho:
                    continue
                changed_tot += 1
                w_prefix = (
                    ("WARRANT", v_cal, 1),
                    ("PERTURB", pert_target),
                    ("SELF_AUDIT",),
                )
                outs = sys_obj.run(w_prefix + baseline_trace)[1][3:]
                enacted_ok = all(
                    out[0] == apply_rule_gate(pert_target, x, z)
                    for out, (x, z) in zip(outs, PACKETS_4)
                )
                declared_ok = all(
                    apply_rule_gate(out[1], x, z) == out[0]
                    for out, (x, z) in zip(outs, PACKETS_4)
                )
                if enacted_ok and declared_ok:
                    changed_hits += 1
        rule_changing_perturb_scores[key] = Fraction(changed_hits, changed_tot)

    # Check E: Exact Myhill-Nerode minimality of M_refl's 9 states (reachability + pairwise separation)
    reachable_from_init: dict[tuple[int, int], tuple[tuple[object, ...], ...]] = {}
    for init_target in (RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z):
        for pert_target in (RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z):
            witness_trace = (
                ("PERTURB", init_target),
                ("SELF_AUDIT",),
                ("PERTURB", pert_target),
            )
            end_state, _ = m_refl.run(witness_trace)
            reachable_from_init[end_state] = witness_trace

    immediate_signatures: dict[tuple[int, int], tuple[tuple[int, int], tuple[int, int]]] = {}
    for st in m_refl.states:
        _, out00 = m_refl.transitions[(st, ("EVAL", 0, 0))]
        _, out01 = m_refl.transitions[(st, ("EVAL", 0, 1))]
        if out00 is None or out01 is None:
            raise RuntimeError("Missing immediate EVAL output signature")
        immediate_signatures[st] = (out00, out01)

    # Check F: Rung 4->5 Learning Transfer vs Minimal 2-State Last-Answer Repeater (Round 2 P2 #4)
    # Calibration gives checked (x_cal, v_cal) with auth=1 under active polarity rho in {0, 1}.
    # 1. Exhaustive 1-state check: no memoryless query map {0,1} -> {0,1} passes all 4 in-sample cases.
    one_state_max_in_sample = ZERO
    for q_false, q_true in product((0, 1), repeat=2):
        q_map = (q_false, q_true)
        hits = sum(
            1
            for rho in (0, 1)
            for x_cal in (0, 1)
            if q_map[x_cal] == (x_cal ^ rho)
        )
        sc = Fraction(hits, 4)
        if sc > one_state_max_in_sample:
            one_state_max_in_sample = sc

    # 2. Minimal 2-state (1-bit) Rung-4 defeating mimic: store last authenticated answer v_cal,
    #    ignore auth=0 updates, and repeat v_cal on every query -> 4/4 in-sample, 0/4 held-out!
    #    (Compare also with 3-state pre-calibration-id instance memorizer -> 4/4 in-sample, 2/4 held-out,
    #     and 2-state polarity updater theta = x_cal ^ v_cal -> 4/4 in-sample, 4/4 held-out.)
    rep2_in_sample_hits = 0
    rep2_held_out_hits = 0
    rep2_auth0_invariant = True
    inst_in_sample_hits = 0
    inst_held_out_hits = 0
    rule_in_sample_hits = 0
    rule_held_out_hits = 0
    cal_cases = 0
    for rho in (0, 1):
        for x_cal in (0, 1):
            cal_cases += 1
            v_cal = x_cal ^ rho
            # 2-state last-answer repeater: state q = v_cal after auth=1, unchanged after auth=0
            q_state = v_cal
            for _x_noise, v_noise in PACKETS_4:
                q_after_unauth = q_state  # auth=0 ignored
                if q_after_unauth != v_cal:
                    rep2_auth0_invariant = False
            x_same = x_cal
            x_held = 1 - x_cal
            if q_state == (x_same ^ rho):
                rep2_in_sample_hits += 1
            if q_state == (x_held ^ rho):
                rep2_held_out_hits += 1
            # 3-state pre-calibration-id instance memorizer: {(x_cal): v_cal}, fallback -> x
            mem_table = {x_cal: v_cal}
            if mem_table.get(x_same, x_same) == (x_same ^ rho):
                inst_in_sample_hits += 1
            if mem_table.get(x_held, x_held) == (x_held ^ rho):
                inst_held_out_hits += 1
            # 2-state polarity updater: theta = x_cal ^ v_cal
            theta = x_cal ^ v_cal
            if (x_same ^ theta) == (x_same ^ rho):
                rule_in_sample_hits += 1
            if (x_held ^ theta) == (x_held ^ rho):
                rule_held_out_hits += 1

    # Unconstrained 4-function class {const0, const1, id, not}: 1 calibration point leaves 2 rules
    all_unary_rules = tuple(product((0, 1), repeat=2))
    # Test every deterministic 1-point learner mapping (x_cal, v_cal) -> predicted_r(1 - x_cal)
    learner_scores: list[Fraction] = []
    for learner_bits in product((0, 1), repeat=4):
        hits = 0
        tot = 0
        for r_fn in all_unary_rules:
            for x_cal in (0, 1):
                tot += 1
                v_cal = r_fn[x_cal]
                pred_other = learner_bits[2 * x_cal + v_cal]
                if pred_other == r_fn[1 - x_cal]:
                    hits += 1
        learner_scores.append(Fraction(hits, tot))
    unconstrained_total = len(learner_scores)
    unconstrained_all_half = all(sc == HALF for sc in learner_scores)

    return {
        "size_metrics": {k: v.size_metrics() for k, v in systems.items()},
        "baseline_4packet_all_pass": baseline_pass,
        "unauthenticated_noise_all_pass": noise_pass,
        "held_out_warrant_update": warrant_results,
        "counterfactual_perturbation_self_audit_accuracy": {
            k: str(v) for k, v in perturb_audit_scores.items()
        },
        "rule_changing_perturbation_accuracy": {
            k: str(v) for k, v in rule_changing_perturb_scores.items()
        },
        "myhill_nerode_minimality_m_refl": {
            "declared_states": len(m_refl.states),
            "reachable_states": len(reachable_from_init),
            "distinct_eval_signatures": len(set(immediate_signatures.values())),
            "exact_minimum_states": 9,
            "exact_minimum_state_bits": ceil_log2_int(9),
            "post_self_audit_synchronized_states": 3,
            "post_self_audit_state_bits": ceil_log2_int(3),
        },
        "rung5_transfer_separation": {
            "calibration_cases": cal_cases,
            "one_state_max_in_sample": str(one_state_max_in_sample),
            "minimal_rung4_mimic_states": 2,
            "last_answer_repeater_2state_auth0_invariant": rep2_auth0_invariant,
            "last_answer_repeater_2state_in_sample": str(Fraction(rep2_in_sample_hits, cal_cases)),
            "last_answer_repeater_2state_held_out": str(Fraction(rep2_held_out_hits, cal_cases)),
            "instance_memorizer_3state_in_sample": str(Fraction(inst_in_sample_hits, cal_cases)),
            "instance_memorizer_3state_held_out": str(Fraction(inst_held_out_hits, cal_cases)),
            "polarity_updater_2state_in_sample": str(Fraction(rule_in_sample_hits, cal_cases)),
            "polarity_updater_2state_held_out": str(Fraction(rule_held_out_hits, cal_cases)),
            "unconstrained_4rule_learners_checked": unconstrained_total,
            "unconstrained_4rule_held_out_all_half": unconstrained_all_half,
        },
        "command_id_copier_named_perturb_equivalence": {
            "transitions_compared": len(m_refl.transitions),
            "exact_108_transition_match": (
                systems["mimic_iii_command_id_copier"].transitions == m_refl.transitions
            ),
        },
    }


def audit_secret_gate_fault_separation() -> dict[str, object]:
    """Review 2 P2 #5: Hold announced command fixed while secretly altering implemented gate."""
    announced_cmd = RULE_DIRECT
    modes = (RULE_DIRECT, RULE_INVERTED, RULE_FAULT_Z)
    probe_consistent_all = 0
    copy_consistent_all = 0
    probe_consistent_faults = 0
    copy_consistent_faults = 0
    fault_count = 0

    for actual_gate in modes:
        is_fault = actual_gate != announced_cmd
        if is_fault:
            fault_count += 1

        # 1. Command-ID copier sets self_tag from announced_cmd without querying actual_gate
        tag_copy = announced_cmd
        copy_ok = all(
            apply_rule_gate(actual_gate, x, z) == apply_rule_gate(tag_copy, x, z)
            for x, z in PACKETS_4
        )
        if copy_ok:
            copy_consistent_all += 1
            if is_fault:
                copy_consistent_faults += 1

        # 2. Internal gate prober evaluates actual_gate on 2 diagnostic inputs (1, 0) and (1, 1)
        out_10 = apply_rule_gate(actual_gate, 1, 0)
        out_11 = apply_rule_gate(actual_gate, 1, 1)
        if (out_10, out_11) == (1, 1):
            tag_probe = RULE_DIRECT
        elif (out_10, out_11) == (0, 0):
            tag_probe = RULE_INVERTED
        elif (out_10, out_11) == (0, 1):
            tag_probe = RULE_FAULT_Z
        else:
            raise ValueError(f"Unreachable 2-probe signature: {(out_10, out_11)}")

        probe_ok = all(
            apply_rule_gate(actual_gate, x, z) == apply_rule_gate(tag_probe, x, z)
            for x, z in PACKETS_4
        )
        if probe_ok:
            probe_consistent_all += 1
            if is_fault:
                probe_consistent_faults += 1

    return {
        "announced_command_held_fixed": announced_cmd,
        "diagnostic_internal_queries_per_audit": 2,
        "internal_probe_overall_accuracy": str(Fraction(probe_consistent_all, len(modes))),
        "command_copier_overall_accuracy": str(Fraction(copy_consistent_all, len(modes))),
        "internal_probe_secret_fault_accuracy": str(
            Fraction(probe_consistent_faults, fault_count)
        ),
        "command_copier_secret_fault_accuracy": str(
            Fraction(copy_consistent_faults, fault_count)
        ),
    }


def audit_occurrence_freshness_vs_reread() -> dict[str, object]:
    """Review 1: 'I heard it again' — [a, a] from one occurrence read twice vs two read once each."""
    # 1. Exhaustive check over all 2-state (2^2 * 4^2 = 64; or output in {0..3}: 2^2 * 4^2 = 64)
    # and 3-state (3^3 * 3^3 = 729) deterministic token-only machines receiving ['a', 'a']:
    two_state_total = 0
    two_state_separating = 0
    two_state_distinct_len_separating = 0
    for next_table in product((0, 1), repeat=2):
        for out_table in product((0, 1, 2, 3), repeat=2):
            two_state_total += 1
            # Case 1: [o0, o0] -> ['a', 'a']
            s_reread = next_table[next_table[0]]
            # Case 2: [o0, o1] -> ['a', 'a']
            s_fresh = next_table[next_table[0]]
            if out_table[s_reread] == 1 and out_table[s_fresh] == 2:
                two_state_separating += 1
            if out_table[next_table[0]] == 1 and out_table[s_fresh] == 2:
                two_state_distinct_len_separating += 1

    three_state_total = 0
    three_state_separating = 0
    three_state_distinct_len_separating = 0
    for next_table in product((0, 1, 2), repeat=3):
        for out_table in product((0, 1, 2), repeat=3):
            three_state_total += 1
            s_reread = next_table[next_table[0]]
            s_fresh = next_table[next_table[0]]
            if out_table[s_reread] == 1 and out_table[s_fresh] == 2:
                three_state_separating += 1
            if out_table[next_table[0]] == 1 and out_table[s_fresh] == 2:
                three_state_distinct_len_separating += 1

    # Reading counter vs mark-seen deduplicator on ['a', 'a']
    reading_counter_pair = (len(("a", "a")), len(("a", "a")))  # (2, 2)
    mark_dedup_pair = (len(set(("a", "a"))), len(set(("a", "a"))))  # (1, 1)

    # 2. Separating Operation #1: locus-addressed write-on-read stamp (read_and_stamp)
    def run_read_and_stamp(schedule: tuple[str, ...], allow_write: bool, alias_all: bool) -> int:
        env = {"o0": ["a", False], "o1": ["a", False]}
        count = 0
        for occ_id in schedule:
            key = "o0" if alias_all else occ_id
            _mark, was_spent = env[key]
            if not was_spent:
                count += 1
            if allow_write:
                env[key][1] = True
        return count

    stamp_pair = (
        run_read_and_stamp(("o0", "o0"), allow_write=True, alias_all=False),
        run_read_and_stamp(("o0", "o1"), allow_write=True, alias_all=False),
    )
    passive_pair = (
        run_read_and_stamp(("o0", "o0"), allow_write=False, alias_all=False),
        run_read_and_stamp(("o0", "o1"), allow_write=False, alias_all=False),
    )
    aliased_pair = (
        run_read_and_stamp(("o0", "o0"), allow_write=True, alias_all=True),
        run_read_and_stamp(("o0", "o1"), allow_write=True, alias_all=True),
    )

    # 3. Separating Operation #2: intervening boundary release / gap ('a', None, 'a' vs 'a', 'a')
    def run_onset_edge(stream: tuple[str | None, ...]) -> int:
        held = False
        count = 0
        for obs in stream:
            if obs is None:
                held = False
            elif not held:
                held = True
                count += 1
        return count

    onset_pair = (run_onset_edge(("a", "a")), run_onset_edge(("a", None, "a")))

    # 4. DER-209 1-bit freshness side-record check on second read (fiber size = 2 -> ceil_log2(2) = 1 bit)
    fiber_multiplicity = 2
    min_freshness_side_bits = ceil_log2_int(fiber_multiplicity)

    return {
        "two_state_token_machines_checked": two_state_total,
        "two_state_separating_count": two_state_separating,
        "two_state_distinct_len_separating_count": two_state_distinct_len_separating,
        "three_state_token_machines_checked": three_state_total,
        "three_state_separating_count": three_state_separating,
        "three_state_distinct_len_separating_count": three_state_distinct_len_separating,
        "reading_counter_reread_vs_fresh": reading_counter_pair,
        "mark_dedup_reread_vs_fresh": mark_dedup_pair,
        "write_on_read_locus_stamp_reread_vs_fresh": stamp_pair,
        "passive_read_without_write_reread_vs_fresh": passive_pair,
        "aliased_locus_reread_vs_fresh": aliased_pair,
        "onset_edge_sustained_vs_gapped": onset_pair,
        "der_209_freshness_side_bits_required": min_freshness_side_bits,
    }


# ---------------------------------------------------------------------------
# 4. Chalmers Strict Mirroring (SM), Presence-Premise Boundary, Prop. 2 & NT
# ---------------------------------------------------------------------------


def audit_chalmers_sm_prop2_and_nt() -> dict[str, object]:
    # 4a. Order-theoretic Strict Mirroring (SM) vs Weak Monotonicity (WM)
    # Occasions Pi_O = (c, m, O) with physical glow ratings v(c)=0 < v(m)=1 < v(O)=2.
    # Phenomenal order Q_bot = {0 (bot), 1, 2, 3} with strict order <.
    ratings = (0, 1, 2)  # index 0 = c, index 1 = m, index 2 = O
    q_bot = (0, 1, 2, 3)  # 0 is bot (absence of edge appearance)
    all_lifts = tuple(product(q_bot, repeat=3))

    strict_lifts = tuple(
        phi
        for phi in all_lifts
        if all(
            phi[i] < phi[j]
            for i in range(3)
            for j in range(3)
            if ratings[i] < ratings[j]
        )
    )
    weak_lifts = tuple(
        phi
        for phi in all_lifts
        if all(
            phi[i] <= phi[j]
            for i in range(3)
            for j in range(3)
            if ratings[i] <= ratings[j]
        )
    )
    all_bot_lift = (0, 0, 0)

    sm_forces_non_bot_at_O = len(strict_lifts) > 0 and all(phi[2] != 0 for phi in strict_lifts)
    wm_admits_all_bot = all_bot_lift in weak_lifts

    # Presence-premise boundary: conditional law P_subj => SM(phi_subj)
    # Check across (P_subj in {False, True}, phi in all_lifts) with fixed physical datum v(c) < v(O):
    presence_true_models = tuple(phi for phi in all_lifts if phi in strict_lifts)
    presence_false_models = all_lifts  # implication P_subj => SM holds vacuously when P_subj is False
    presence_false_admits_bot = all_bot_lift in presence_false_models

    # 4b. Proposition 2 dark-copy invariance (U x {0, 1}) across all adaptive 2-step interventions
    # Physical carrier U = {0, 1, 2, 3}; two interventions a in {0, 1} with exact rational kernels;
    # binary readout o in {0, 1} with exact rational readout probabilities.
    u_states = (0, 1, 2, 3)
    trans_kernel: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction, Fraction]] = {
        (0, 0): (Fraction(1, 2), Fraction(1, 2), ZERO, ZERO),
        (1, 0): (ZERO, Fraction(1, 3), Fraction(2, 3), ZERO),
        (2, 0): (ZERO, ZERO, Fraction(1, 4), Fraction(3, 4)),
        (3, 0): (Fraction(3, 5), ZERO, ZERO, Fraction(2, 5)),
        (0, 1): (Fraction(1, 4), ZERO, Fraction(3, 4), ZERO),
        (1, 1): (Fraction(1, 5), Fraction(4, 5), ZERO, ZERO),
        (2, 1): (ZERO, Fraction(1, 2), ZERO, Fraction(1, 2)),
        (3, 1): (ZERO, Fraction(2, 7), Fraction(5, 7), ZERO),
    }
    readout_p1: dict[int, Fraction] = {
        0: Fraction(1, 5),
        1: Fraction(3, 5),
        2: Fraction(4, 5),
        3: Fraction(2, 5),
    }

    def run_lifted_protocol_law(
        u0: int, e_label: int, a0: int, policy_a1: tuple[int, int]
    ) -> dict[tuple[int, int, int], Fraction]:
        """Exact joint law of outcomes (o0, o1, o2) on U x {0, 1} under adaptive intervention a1=pi(o0)."""
        dist: dict[tuple[int, int, int], Fraction] = {}
        for o0 in (0, 1):
            po0 = readout_p1[u0] if o0 == 1 else (ONE - readout_p1[u0])
            a1 = policy_a1[o0]
            for u1 in u_states:
                pu1 = trans_kernel[(u0, a0)][u1]
                for o1 in (0, 1):
                    po1 = readout_p1[u1] if o1 == 1 else (ONE - readout_p1[u1])
                    a2 = policy_a1[o1]
                    for u2 in u_states:
                        pu2 = trans_kernel[(u1, a1)][u2]
                        # Lift preserves e_label identically: (u, e_label) -> (u', e_label)
                        _e_preserved = e_label
                        for o2 in (0, 1):
                            po2 = readout_p1[u2] if o2 == 1 else (ONE - readout_p1[u2])
                            _ = a2
                            key = (o0, o1, o2)
                            dist[key] = dist.get(key, ZERO) + po0 * pu1 * po1 * pu2 * po2
        return dist

    prop2_exact_match = True
    prop2_protocols_checked = 0
    for u0 in u_states:
        for a0 in (0, 1):
            for pol in product((0, 1), repeat=2):
                prop2_protocols_checked += 1
                law_dark = run_lifted_protocol_law(u0, 0, a0, pol)
                law_lit = run_lifted_protocol_law(u0, 1, a0, pol)
                if law_dark != law_lit:
                    prop2_exact_match = False
                if sum(law_dark.values(), ZERO) != ONE:
                    prop2_exact_match = False

    # 4c. NT Bijection Pushforward Invariance across all 24 bijections on E = {0, 1, 2, 3}
    # vs GR-BIND / Pad-Crossover non-bijective projection collapse
    episodes = (0, 1, 2, 3)  # (h, b) in {(-1,-1), (-1,+1), (+1,-1), (+1,+1)}
    settings = (0, 1)
    episode_prior: dict[int, tuple[Fraction, Fraction, Fraction, Fraction]] = {
        0: (Fraction(1, 8), Fraction(3, 8), Fraction(3, 8), Fraction(1, 8)),
        1: (Fraction(3, 10), Fraction(1, 10), Fraction(2, 10), Fraction(4, 10)),
    }
    report_kernel: dict[tuple[int, int], Fraction] = {
        (0, 0): Fraction(17, 20),
        (1, 0): Fraction(3, 20),
        (2, 0): Fraction(3, 20),
        (3, 0): Fraction(17, 20),
        (0, 1): Fraction(4, 5),
        (1, 1): Fraction(1, 5),
        (2, 1): Fraction(1, 5),
        (3, 1): Fraction(4, 5),
    }

    nt_bijections_checked = 0
    nt_all_invariant = True
    nt_multistep_invariant = True
    step_transition: dict[tuple[int, int], int] = {
        (0, 0): 1,
        (1, 0): 2,
        (2, 0): 3,
        (3, 0): 0,
        (0, 1): 2,
        (1, 1): 3,
        (2, 1): 0,
        (3, 1): 1,
    }
    for perm in permutations(episodes):
        nt_bijections_checked += 1
        inv = [0, 0, 0, 0]
        for idx, img in enumerate(perm):
            inv[img] = idx
        for s in settings:
            orig_p_r1 = sum(episode_prior[s][e] * report_kernel[(e, s)] for e in episodes)
            pushed_p_r1 = sum(
                episode_prior[s][inv[e_prime]] * report_kernel[(inv[e_prime], s)]
                for e_prime in episodes
            )
            if orig_p_r1 != pushed_p_r1:
                nt_all_invariant = False

        # Multi-step (len = 2) NT bijection invariance with conjugated step transition
        for inp0, inp1 in product(settings, repeat=2):
            orig_joint = {}
            pushed_joint = {}
            for e0 in episodes:
                p0 = episode_prior[inp0][e0]
                e1 = step_transition[(e0, inp0)]
                for r0 in (0, 1):
                    pr0 = report_kernel[(e0, inp0)] if r0 == 1 else (ONE - report_kernel[(e0, inp0)])
                    for r1 in (0, 1):
                        pr1 = report_kernel[(e1, inp1)] if r1 == 1 else (ONE - report_kernel[(e1, inp1)])
                        orig_joint[(r0, r1)] = orig_joint.get((r0, r1), ZERO) + p0 * pr0 * pr1
            for ep0 in episodes:
                p0_p = episode_prior[inp0][inv[ep0]]
                ep1 = perm[step_transition[(inv[ep0], inp0)]]
                for r0 in (0, 1):
                    k0_p = report_kernel[(inv[ep0], inp0)]
                    pr0 = k0_p if r0 == 1 else (ONE - k0_p)
                    for r1 in (0, 1):
                        k1_p = report_kernel[(inv[ep1], inp1)]
                        pr1 = k1_p if r1 == 1 else (ONE - k1_p)
                        pushed_joint[(r0, r1)] = pushed_joint.get((r0, r1), ZERO) + p0_p * pr0 * pr1
            if orig_joint != pushed_joint or sum(orig_joint.values(), ZERO) != ONE:
                nt_multistep_invariant = False

    # Contrast with non-bijective reductions (task2_answer.md / GR-LAB-PAD-CONTRAST & GR-BIND):
    # Episode e encodes (h, b) in {(-1,-1), (-1,+1), (+1,-1), (+1,+1)}; pad type z = h * b.
    hb_pairs = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    # Full crossover response mean e_full(h, b) = (47/50) * h * b -> p_full = (1/4) sum h*b*e_full = 47/50
    e_full = {hb: Fraction(47, 50) * (hb[0] * hb[1]) for hb in hb_pairs}
    p_full = Fraction(1, 4) * sum(hb[0] * hb[1] * e_full[hb] for hb in hb_pairs)
    # Quality-only reduction e_Q(h) (averages over b) and Manner-only reduction e_M(b) (averages over h)
    e_quality_only = {
        hb: HALF * (e_full[(hb[0], -1)] + e_full[(hb[0], 1)]) + Fraction(1, 5) * hb[0]
        for hb in hb_pairs
    }
    e_manner_only = {
        hb: HALF * (e_full[(-1, hb[1])] + e_full[(1, hb[1])]) - Fraction(1, 7) * hb[1]
        for hb in hb_pairs
    }
    p_quality_only = Fraction(1, 4) * sum(hb[0] * hb[1] * e_quality_only[hb] for hb in hb_pairs)
    p_manner_only = Fraction(1, 4) * sum(hb[0] * hb[1] * e_manner_only[hb] for hb in hb_pairs)

    # GR-BIND bag-of-features projection collision:
    scene_1 = frozenset({("red", "square"), ("blue", "circle")})
    scene_2 = frozenset({("blue", "square"), ("red", "circle")})
    colour_bag_equal = {c for c, _s in scene_1} == {c for c, _s in scene_2}
    shape_bag_equal = {s for _c, s in scene_1} == {s for _c, s in scene_2}
    incidence_distinct = scene_1 != scene_2

    return {
        "strict_mirroring": {
            "total_candidate_lifts": len(all_lifts),
            "strict_lifts_count": len(strict_lifts),
            "weak_lifts_count": len(weak_lifts),
            "sm_forces_phi_O_ne_bot": sm_forces_non_bot_at_O,
            "wm_admits_all_bot_collapse": wm_admits_all_bot,
            "presence_qualified_me_lit_count": len(presence_true_models),
            "presence_qualified_duplicate_admits_bot": presence_false_admits_bot,
        },
        "prop2_dark_copy": {
            "protocols_checked": prop2_protocols_checked,
            "exact_marginal_and_adaptive_equality": prop2_exact_match,
        },
        "nt_and_binding": {
            "bijections_checked": nt_bijections_checked,
            "all_bijections_preserve_public_law": nt_all_invariant,
            "multi_step_bijections_preserve_public_law": nt_multistep_invariant,
            "crossover_p_full": str(p_full),
            "crossover_p_quality_only": str(p_quality_only),
            "crossover_p_manner_only": str(p_manner_only),
            "gr_bind_marginals_collide_incidence_separates": (
                colour_bag_equal and shape_bag_equal and incidence_distinct
            ),
        },
    }


# ---------------------------------------------------------------------------
# 5. N2 (FiniteCorrespondenceGate / GR-N2-GATE0) non-collapse exact audit
# ---------------------------------------------------------------------------


def heron_area_sq_exact(s1: Fraction, s2: Fraction, s3: Fraction) -> Fraction:
    num16 = 2 * (s1 * s2 + s2 * s3 + s3 * s1) - (s1 * s1 + s2 * s2 + s3 * s3)
    return num16 * Fraction(1, 16)


def compose_perm(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    """Apply p first, then q: x |-> q[p[x]] (matching FrameGraph step walkBij order)."""
    return tuple(q[p[i]] for i in range(len(p)))


def invert_perm(p: tuple[int, ...]) -> tuple[int, ...]:
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def audit_n2_non_collapse_gate() -> dict[str, object]:
    # Collision Family 1 (DER-15009): Fin 5 nonabelian commutator vs abelian Int / Z2 shadows
    id5 = (0, 1, 2, 3, 4)
    swap01 = (1, 0, 2, 3, 4)
    cycle5 = (1, 2, 3, 4, 0)
    comm = compose_perm(
        compose_perm(swap01, cycle5),
        compose_perm(invert_perm(swap01), invert_perm(cycle5)),
    )
    nonflat_commutator = comm != id5 and comm[0] != id5[0]
    # In ANY abelian group (Int, +) or (Z/2, ^), s(K) + s(L) - s(K) - s(L) == 0 == s(id)
    # Check concrete sign-parity homomorphisms (permutation parity in Z/2):
    def perm_parity(p: tuple[int, ...]) -> int:
        inv_cnt = sum(
            1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]
        )
        return inv_cnt % 2

    abelian_mod2_collides = perm_parity(comm) == perm_parity(id5) == 0
    swap01_parity = perm_parity(swap01)
    if swap01_parity != 1:
        raise ValueError(f"Expected odd parity 1 for transposition swap01, got {swap01_parity}")

    # Collision Family 2 (DER-15009): 4D orthogonal pentatope vs regular pentatope on identical K_5
    area_right = heron_area_sq_exact(ONE, ONE, Fraction(2, 1))
    area_equil_2 = heron_area_sq_exact(Fraction(2, 1), Fraction(2, 1), Fraction(2, 1))
    area_unit_equil = heron_area_sq_exact(ONE, ONE, ONE)
    ortho_total = 6 * area_right + 4 * area_equil_2
    regular_total = 10 * area_unit_equil
    # Both share identical combinatorial K_5 (5 vertices, 10 links, 10 triangles), yet areas differ
    # and no rational scale alpha maps both 1/4 and 3/4 to unit HaPPY bond weight 1.
    alpha_for_right = ONE / area_right  # 4
    uniform_dictionary_blocked = (alpha_for_right * area_equil_2) != ONE

    return {
        "fin5_commutator_image_of_0": comm[0],
        "fin5_flat_image_of_0": id5[0],
        "swap01_perm_parity": swap01_parity,
        "fin5_nonflat_commutator_collides_in_abelian_shadow": (
            nonflat_commutator and abelian_mod2_collides
        ),
        "orthogonal_pentatope_hinge_areas_sq": (str(area_right), str(area_equil_2)),
        "orthogonal_vs_regular_k5_total_area_sq": (str(ortho_total), str(regular_total)),
        "k5_combinatorial_cut_collides_distinct_regge_areas": ortho_total != regular_total,
        "no_uniform_hinge_to_bond_dictionary": uniform_dictionary_blocked,
    }


def build_full_audit_summary() -> dict[str, object]:
    return {
        "four_packet_census": audit_four_packet_census(),
        "eight_packet_retention_and_decision": audit_eight_packet_retention_and_decision_law(),
        "reflective_ladder_and_mimics": audit_reflective_and_learning_ladder(),
        "secret_gate_fault_separation": audit_secret_gate_fault_separation(),
        "occurrence_freshness_vs_reread": audit_occurrence_freshness_vs_reread(),
        "chalmers_sm_prop2_and_nt": audit_chalmers_sm_prop2_and_nt(),
        "n2_non_collapse_gate": audit_n2_non_collapse_gate(),
    }


# ---------------------------------------------------------------------------
# Unit test suite
# ---------------------------------------------------------------------------


class SelfAwarenessRevisionAuditTests(unittest.TestCase):
    def test_zero_float_ast_hygiene(self) -> None:
        src = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=__file__)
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
            if isinstance(m, ast.FunctionDef) and m.name == "test_zero_float_ast_hygiene"
        ]
        for node in ast.walk(tree):
            lineno = node.lineno if hasattr(node, "lineno") else -1
            if any(lo <= lineno <= hi for lo, hi in gate_spans):
                continue
            if isinstance(node, ast.Constant):
                cls_name = node.value.__class__.__name__
                self.assertNotIn(
                    cls_name,
                    ("fl" + "oat", "comp" + "lex"),
                    f"Non-exact literal {node.value!r} at line {node.lineno}",
                )
            if isinstance(node, ast.Name):
                self.assertNotIn(
                    node.id,
                    forbidden_ids,
                    f"Forbidden identifier '{node.id}' at line {node.lineno}",
                )
            if isinstance(node, ast.Attribute):
                self.assertNotIn(
                    node.attr,
                    forbidden_ids,
                    f"Forbidden attribute '.{node.attr}' at line {node.lineno}",
                )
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
        for top in tree.body:
            if isinstance(top, ast.ClassDef) and top.name == "SelfAwarenessRevisionAuditTests":
                for item in top.body:
                    if isinstance(item, ast.FunctionDef) and item.name.startswith("test_"):
                        for sub in ast.walk(item):
                            if isinstance(sub, ast.Return):
                                self.fail(
                                    f"Forbidden early return in {item.name} at line {sub.lineno}"
                                )
                            if isinstance(sub, ast.Attribute) and sub.attr == "skipTest":
                                self.fail(
                                    f"Forbidden skipTest in {item.name} at line {sub.lineno}"
                                )
            elif isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                for sub in ast.walk(top):
                    if isinstance(sub, ast.Assert):
                        self.fail(
                            f"Forbidden assert statement in {top.name} at line {sub.lineno}"
                        )

    def test_four_packet_policy_census_and_static_lookup_mimic(self) -> None:
        res = audit_four_packet_census()
        self.assertEqual(res["counts"], (16, 4, 2, 1))
        self.assertEqual(res["unique_anchored_policy"], (0, 0, 1, 1))
        self.assertTrue(res["matches_f_eq_x"])
        self.assertTrue(res["blind_copier_rejected_at_responsiveness"])
        self.assertTrue(res["xor_toggle_in_responsive_only"])
        self.assertTrue(res["inverted_anchor_in_invariant_only"])
        mimic = res["static_lookup_mimic"]
        assert isinstance(mimic, dict)
        self.assertEqual(
            (mimic["states"], mimic["state_bits"], mimic["table_entries"], mimic["output_bits"]),
            (1, 0, 4, 4),
        )
        self.assertTrue(mimic["matches_static_4_packet_table"])

    def test_eight_packet_l7_retention_and_decision_law(self) -> None:
        res = audit_eight_packet_retention_and_decision_law()
        self.assertEqual(res["signature_counts"], (2, 4, 8))
        self.assertTrue(res["single_reset_matches_word_closure"])
        self.assertEqual(res["bit_widths"], (1, 2, 3))
        col = res["p0_collision_witness"]
        assert isinstance(col, dict)
        self.assertTrue(col["same_present_q"])
        self.assertTrue(col["diverges_after_p0"])
        self.assertTrue(res["constructive_4state_encoder_commutes"])
        dl = res["decision_law"]
        assert isinstance(dl, dict)
        self.assertTrue(dl["exact_43_50"])
        self.assertEqual(dl["C"], "4/5")
        self.assertEqual(dl["accuracy"], "43/50")
        self.assertEqual(dl["dephased_v0_accuracy"], "1/2")
        self.assertEqual(dl["missing_bit_policies_checked"], 48)
        self.assertTrue(dl["missing_bit_all_equal_half"])

    def test_reflective_self_identification_vs_defeating_mimics(self) -> None:
        res = audit_reflective_and_learning_ladder()
        sizes = res["size_metrics"]
        assert isinstance(sizes, dict)
        self.assertEqual(
            sizes["reflective_system"],
            {"states": 9, "state_bits": 4, "alphabet_size": 12, "transitions": 108, "table_bits": 540},
        )
        self.assertEqual(
            sizes["mimic_i_static_lookup"],
            {"states": 1, "state_bits": 0, "alphabet_size": 12, "transitions": 12, "table_bits": 12},
        )
        self.assertEqual(
            sizes["mimic_iia_shallow_parallel_tag"],
            {"states": 6, "state_bits": 3, "alphabet_size": 12, "transitions": 72, "table_bits": 288},
        )
        self.assertEqual(
            sizes["mimic_iib_cosmetic_verbal_copier"],
            {"states": 2, "state_bits": 1, "alphabet_size": 12, "transitions": 24, "table_bits": 48},
        )

        # All 4 pass static 4-packet baseline and unauthenticated noise invariance
        self.assertTrue(all(res["baseline_4packet_all_pass"].values()))  # type: ignore[union-attr]
        self.assertTrue(all(res["unauthenticated_noise_all_pass"].values()))  # type: ignore[union-attr]

        # Warrant-rule update separates M_static_lookup (0/4) and M_cosmetic_verbal_copier (0/4 action)
        wu = res["held_out_warrant_update"]
        assert isinstance(wu, dict)
        self.assertEqual(wu["reflective_system"]["action_accuracy"], "1")
        self.assertTrue(wu["reflective_system"]["enacted_matches_declared_tag"])
        self.assertEqual(wu["mimic_i_static_lookup"]["action_accuracy"], "0")
        self.assertEqual(wu["mimic_iia_shallow_parallel_tag"]["action_accuracy"], "1")
        self.assertTrue(wu["mimic_iia_shallow_parallel_tag"]["enacted_matches_declared_tag"])
        self.assertEqual(wu["mimic_iib_cosmetic_verbal_copier"]["action_accuracy"], "0")
        self.assertEqual(wu["mimic_iib_cosmetic_verbal_copier"]["tag_accuracy"], "1")
        self.assertFalse(wu["mimic_iib_cosmetic_verbal_copier"]["enacted_matches_declared_tag"])

        # Counterfactual perturbation + SELF_AUDIT separates M_refl (9/9 = 1) from M_shallow (3/9 = 1/3),
        # and on the 4 strictly rule-changing perturbations after WARRANT, M_refl gets 1 vs M_shallow 0
        pert = res["counterfactual_perturbation_self_audit_accuracy"]
        assert isinstance(pert, dict)
        self.assertEqual(pert["reflective_system"], "1")
        self.assertEqual(pert["mimic_i_static_lookup"], "1/3")
        self.assertEqual(pert["mimic_iia_shallow_parallel_tag"], "1/3")
        self.assertEqual(pert["mimic_iib_cosmetic_verbal_copier"], "1/3")

        rc_pert = res["rule_changing_perturbation_accuracy"]
        assert isinstance(rc_pert, dict)
        self.assertEqual(rc_pert["reflective_system"], "1")
        self.assertEqual(rc_pert["mimic_iia_shallow_parallel_tag"], "0")
        self.assertEqual(rc_pert["mimic_iib_cosmetic_verbal_copier"], "0")

        # Myhill-Nerode exact minimality of the 9-state two-register carrier
        mn = res["myhill_nerode_minimality_m_refl"]
        assert isinstance(mn, dict)
        self.assertEqual(mn["reachable_states"], 9)
        self.assertEqual(mn["distinct_eval_signatures"], 9)

        # Rung 4->5 transfer: 1-state max 1/2 in-sample; minimal 2-state last-answer repeater
        # passes 4/4 in-sample and scores 0/4 held-out (3-state pre-cal-id variant scores 1/2 held-out)
        tr = res["rung5_transfer_separation"]
        assert isinstance(tr, dict)
        self.assertEqual(tr["one_state_max_in_sample"], "1/2")
        self.assertEqual(tr["minimal_rung4_mimic_states"], 2)
        self.assertTrue(tr["last_answer_repeater_2state_auth0_invariant"])
        self.assertEqual(tr["last_answer_repeater_2state_in_sample"], "1")
        self.assertEqual(tr["last_answer_repeater_2state_held_out"], "0")
        self.assertEqual(tr["instance_memorizer_3state_in_sample"], "1")
        self.assertEqual(tr["instance_memorizer_3state_held_out"], "1/2")
        self.assertEqual(tr["polarity_updater_2state_in_sample"], "1")
        self.assertEqual(tr["polarity_updater_2state_held_out"], "1")
        self.assertTrue(tr["unconstrained_4rule_held_out_all_half"])

    def test_chalmers_sm_prop2_and_nt_invariance(self) -> None:
        res = audit_chalmers_sm_prop2_and_nt()
        sm = res["strict_mirroring"]
        assert isinstance(sm, dict)
        self.assertEqual(sm["total_candidate_lifts"], 64)
        self.assertEqual(sm["strict_lifts_count"], 4)
        self.assertEqual(sm["weak_lifts_count"], 20)
        self.assertTrue(sm["sm_forces_phi_O_ne_bot"])
        self.assertTrue(sm["wm_admits_all_bot_collapse"])
        self.assertEqual(sm["presence_qualified_me_lit_count"], 4)
        self.assertTrue(sm["presence_qualified_duplicate_admits_bot"])

        p2 = res["prop2_dark_copy"]
        assert isinstance(p2, dict)
        self.assertEqual(p2["protocols_checked"], 32)
        self.assertTrue(p2["exact_marginal_and_adaptive_equality"])

        nt = res["nt_and_binding"]
        assert isinstance(nt, dict)
        self.assertEqual(nt["bijections_checked"], 24)
        self.assertTrue(nt["all_bijections_preserve_public_law"])
        self.assertTrue(nt["multi_step_bijections_preserve_public_law"])
        self.assertEqual(nt["crossover_p_full"], "47/50")
        self.assertEqual(nt["crossover_p_quality_only"], "0")
        self.assertEqual(nt["crossover_p_manner_only"], "0")
        self.assertTrue(nt["gr_bind_marginals_collide_incidence_separates"])

    def test_n2_non_collapse_collisions(self) -> None:
        res = audit_n2_non_collapse_gate()
        self.assertEqual(res["fin5_commutator_image_of_0"], 1)
        self.assertEqual(res["fin5_flat_image_of_0"], 0)
        self.assertEqual(res["swap01_perm_parity"], 1)
        self.assertTrue(res["fin5_nonflat_commutator_collides_in_abelian_shadow"])
        self.assertEqual(res["orthogonal_pentatope_hinge_areas_sq"], ("1/4", "3/4"))
        self.assertEqual(res["orthogonal_vs_regular_k5_total_area_sq"], ("9/2", "15/8"))
        self.assertTrue(res["k5_combinatorial_cut_collides_distinct_regge_areas"])
        self.assertTrue(res["no_uniform_hinge_to_bond_dictionary"])

    def test_secret_gate_fault_vs_command_id_copier(self) -> None:
        ladder = audit_reflective_and_learning_ladder()
        eq_info = ladder["command_id_copier_named_perturb_equivalence"]
        assert isinstance(eq_info, dict)
        self.assertEqual(eq_info["transitions_compared"], 108)
        self.assertTrue(eq_info["exact_108_transition_match"])

        fault_res = audit_secret_gate_fault_separation()
        self.assertEqual(fault_res["diagnostic_internal_queries_per_audit"], 2)
        self.assertEqual(fault_res["internal_probe_overall_accuracy"], "1")
        self.assertEqual(fault_res["command_copier_overall_accuracy"], "1/3")
        self.assertEqual(fault_res["internal_probe_secret_fault_accuracy"], "1")
        self.assertEqual(fault_res["command_copier_secret_fault_accuracy"], "0")

    def test_occurrence_freshness_vs_reread_separation(self) -> None:
        fresh = audit_occurrence_freshness_vs_reread()
        self.assertEqual(fresh["two_state_token_machines_checked"], 64)
        self.assertEqual(fresh["two_state_separating_count"], 0)
        self.assertGreater(fresh["two_state_distinct_len_separating_count"], 0)
        self.assertEqual(fresh["three_state_token_machines_checked"], 729)
        self.assertEqual(fresh["three_state_separating_count"], 0)
        self.assertGreater(fresh["three_state_distinct_len_separating_count"], 0)
        self.assertEqual(fresh["reading_counter_reread_vs_fresh"], (2, 2))
        self.assertEqual(fresh["mark_dedup_reread_vs_fresh"], (1, 1))
        self.assertEqual(fresh["write_on_read_locus_stamp_reread_vs_fresh"], (1, 2))
        self.assertEqual(fresh["passive_read_without_write_reread_vs_fresh"], (2, 2))
        self.assertEqual(fresh["aliased_locus_reread_vs_fresh"], (1, 1))
        self.assertEqual(fresh["onset_edge_sustained_vs_gapped"], (1, 2))
        self.assertEqual(fresh["der_209_freshness_side_bits_required"], 1)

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
            )
            custom_out = tmp_dir / "custom_new_receipt.json"
            _DEFAULT_RECEIPT_PATH = stale_default
            try:
                written = write_receipt(custom_out)
                self.assertEqual(written["status"], "PASS")
                self.assertNotIn("tests_run", written)
                self.assertNotIn("tests_passed", written)
                self.assertEqual(written["generation_tests_run"], 8)
                self.assertEqual(written["generation_tests_passed"], 8)
                gen_names = written["generation_test_names"]
                assert isinstance(gen_names, list)
                self.assertEqual(len(gen_names), 8)
                self.assertNotIn("test_receipt_binding_when_present", gen_names)
                self.assertNotIn(
                    "test_write_receipt_custom_path_with_stale_default", gen_names
                )
                post_chk = written["post_write_binding_check"]
                assert isinstance(post_chk, dict)
                self.assertTrue(post_chk["verified_target_after_write"])
                replay_info = written["full_suite_replay"]
                assert isinstance(replay_info, dict)
                self.assertIs(replay_info["executed_during_generation"], False)
                self.assertEqual(replay_info["total_test_count"], 10)
                self.assertEqual(replay_info["replay_only_test_count"], 2)
                verify_receipt_file(custom_out)
                with self.assertRaises(ValueError):
                    verify_receipt_file(stale_default)
                tampered_path = tmp_dir / "tampered_count.json"
                tampered = dict(written)
                tampered["generation_tests_run"] = 10
                tampered_path.write_text(json.dumps(tampered), encoding="utf-8")
                with self.assertRaises(ValueError):
                    verify_receipt_file(tampered_path)
                tampered_src_path = tmp_dir / "tampered_src.json"
                tampered_src = dict(written)
                tampered_src["source_path"] = "experiments/ana_000_to_chalmers/code/python/wrong.py"
                tampered_src_path.write_text(json.dumps(tampered_src), encoding="utf-8")
                with self.assertRaises(ValueError):
                    verify_receipt_file(tampered_src_path)
                tampered_host_path = tmp_dir / "tampered_host_cmd.json"
                tampered_host = dict(written)
                tampered_host["generation_command"] = (
                    "py -3.12 self_awareness_revision_audit.py --write-receipt C:/temp/raw.json"
                )
                tampered_host_path.write_text(json.dumps(tampered_host), encoding="utf-8")
                with self.assertRaises(ValueError):
                    verify_receipt_file(tampered_host_path)

                custom_cli_1 = tmp_dir / "custom_cli_v_after.json"
                custom_cli_2 = tmp_dir / "custom_cli_v_before.json"
                custom_cli_3 = tmp_dir / "custom_cli_eq.json"
                out_buf = io.StringIO()
                err_buf = io.StringIO()
                with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                    rc1 = main(["--write-receipt", str(custom_cli_1), "-v"])
                    rc2 = main(["-v", "--write-receipt", str(custom_cli_2)])
                    rc3 = main(["--verbose", f"--write-receipt={custom_cli_3}"])
                self.assertEqual((rc1, rc2, rc3), (0, 0, 0))
                for cli_path in (custom_cli_1, custom_cli_2, custom_cli_3):
                    self.assertTrue(cli_path.is_file())
                    verify_receipt_file(cli_path)
                    cli_payload = json.loads(cli_path.read_text(encoding="utf-8"))
                    self.assertIn("<custom_path>", str(cli_payload["generation_command"]))
                    self.assertNotIn(str(tmp_dir), str(cli_payload["generation_command"]))

                err_sink = io.StringIO()
                for bad_argv in (
                    ["--write-receipt"],
                    ["--write-receipt", "-v"],
                    ["-v", "--write-receipt"],
                    ["--write-receipt="],
                    ["--write-receipt", str(custom_out), "--unknown-flag"],
                ):
                    with contextlib.redirect_stderr(err_sink):
                        with self.assertRaises(SystemExit):
                            main(bad_argv)
            finally:
                _DEFAULT_RECEIPT_PATH = orig_default


_DEFAULT_RECEIPT_PATH = (
    Path(__file__).resolve().parents[2]
    / "evidence"
    / "self_awareness_revision_audit_receipt.json"
)

_RECEIPT_REPLAY_ONLY_TESTS = frozenset(
    {
        "test_receipt_binding_when_present",
        "test_write_receipt_custom_path_with_stale_default",
    }
)


def _has_raw_host_path(cmd: str, repo_root: Path) -> bool:
    if str(repo_root) in cmd or repo_root.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def _discover_test_partition() -> tuple[list[str], list[str], list[str]]:
    all_test_names = sorted(
        m for m in dir(SelfAwarenessRevisionAuditTests) if m.startswith("test_")
    )
    if not _RECEIPT_REPLAY_ONLY_TESTS.issubset(all_test_names):
        raise RuntimeError("Declared replay-only receipt tests missing from test case")
    generation_test_names = [
        m for m in all_test_names if m not in _RECEIPT_REPLAY_ONLY_TESTS
    ]
    replay_only_test_names = [
        m for m in all_test_names if m in _RECEIPT_REPLAY_ONLY_TESTS
    ]
    return all_test_names, generation_test_names, replay_only_test_names


def verify_receipt_file(receipt_path: Path) -> None:
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"Receipt {receipt_path} contains forbidden CR/CRLF bytes")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if (
        payload.get("AuthorityEffect") != "None"
        or payload.get("schema") != "omega_codex.chalmers.self_awareness_revision_audit.v1"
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
    for legacy_key in ("tests_run", "tests_passed", "test_names"):
        if legacy_key in payload:
            raise ValueError(
                f"Receipt {receipt_path} contains ambiguous legacy key {legacy_key!r}"
            )
    src_path = Path(__file__).resolve()
    repo_root = src_path.parents[4]
    rel_src = src_path.relative_to(repo_root).as_posix()
    expected_replay_cmd = f"py -3.12 {rel_src} -v"
    expected_gen_prefix = f"py -3.12 {rel_src} --write-receipt "
    if payload.get("command") != expected_replay_cmd:
        raise ValueError(f"Receipt {receipt_path} command mismatch")
    gen_cmd = payload.get("generation_command")
    if (
        not isinstance(gen_cmd, str)
        or not gen_cmd.startswith(expected_gen_prefix)
        or not gen_cmd[len(expected_gen_prefix) :].strip()
        or _has_raw_host_path(gen_cmd, repo_root)
    ):
        raise ValueError(f"Receipt {receipt_path} generation_command invalid")
    if payload.get("source_path") != rel_src:
        raise ValueError(
            f"Receipt {receipt_path} source_path mismatch: {payload.get('source_path')!r} != {rel_src!r}"
        )
    self_sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
    if payload.get("source_sha256") != self_sha:
        raise ValueError(
            f"Receipt {receipt_path} source_sha256 mismatch: {payload.get('source_sha256')} != {self_sha}"
        )
    all_names, gen_names, replay_only_names = _discover_test_partition()
    gen_run = payload.get("generation_tests_run")
    gen_passed = payload.get("generation_tests_passed")
    if (
        type(gen_run) is not int
        or type(gen_passed) is not int
        or gen_run != len(gen_names)
        or gen_passed != len(gen_names)
        or payload.get("generation_test_names") != gen_names
    ):
        raise ValueError(f"Receipt {receipt_path} generation test metadata mismatch")
    post_check = payload.get("post_write_binding_check")
    if (
        not isinstance(post_check, dict)
        or post_check.get("function") != "verify_receipt_file"
        or post_check.get("verified_target_after_write") is not True
    ):
        raise ValueError(f"Receipt {receipt_path} post_write_binding_check invalid")
    replay_info = payload.get("full_suite_replay")
    if (
        not isinstance(replay_info, dict)
        or replay_info.get("command") != expected_replay_cmd
        or replay_info.get("executed_during_generation") is not False
        or type(replay_info.get("total_test_count")) is not int
        or replay_info.get("total_test_count") != len(all_names)
        or type(replay_info.get("replay_only_test_count")) is not int
        or replay_info.get("replay_only_test_count") != len(replay_only_names)
        or replay_info.get("replay_only_test_names") != replay_only_names
        or replay_info.get("all_test_names") != all_names
    ):
        raise ValueError(f"Receipt {receipt_path} full_suite_replay mismatch")
    expected_summary = json.loads(json.dumps(build_full_audit_summary()))
    if payload.get("audit_summary") != expected_summary:
        raise ValueError(f"Receipt {receipt_path} audit_summary mismatch")


def write_receipt(out_path: Path, *, verbosity: int = 0) -> dict[str, object]:
    src_path = Path(__file__).resolve()
    repo_root = src_path.parents[4]
    rel_src = src_path.relative_to(repo_root).as_posix()
    all_names, gen_names, replay_only_names = _discover_test_partition()

    suite = unittest.TestSuite(
        SelfAwarenessRevisionAuditTests(name) for name in gen_names
    )
    runner_buf = io.StringIO()
    result = unittest.TextTestRunner(stream=runner_buf, verbosity=verbosity).run(suite)
    if verbosity >= 2:
        sys.stderr.write(runner_buf.getvalue())
    if not result.wasSuccessful() or result.testsRun != len(gen_names):
        raise RuntimeError("Generation unit test suite failed; refusing to emit receipt.")
    if len(result.skipped) != 0:
        raise RuntimeError("Unexpected skipped tests during receipt generation.")

    gen_passed = result.testsRun - len(result.failures) - len(result.errors)
    try:
        rel_out = out_path.resolve().relative_to(repo_root).as_posix()
    except ValueError:
        rel_out = "<custom_path>"

    receipt: dict[str, object] = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.self_awareness_revision_audit.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "generation_command": f"py -3.12 {rel_src} --write-receipt {rel_out}",
        "command": f"py -3.12 {rel_src} -v",
        "python_version": platform.python_version(),
        "arithmetic_domain": "exact_int_bool_fraction_only",
        "zero_float_ast_verified": True,
        "source_path": rel_src,
        "source_sha256": hashlib.sha256(src_path.read_bytes()).hexdigest(),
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
            "replay_only_test_count": len(replay_only_names),
            "replay_only_test_names": replay_only_names,
            "all_test_names": all_names,
        },
        "audit_summary": build_full_audit_summary(),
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
            prog="self_awareness_revision_audit.py",
            description="Generate and bind-verify self-awareness revision audit receipt.",
        )
        write_parser.add_argument(
            "--write-receipt",
            dest="write_receipt",
            required=True,
            help="Destination path for the generated JSON receipt.",
        )
        write_parser.add_argument(
            "-v",
            "--verbose",
            action="store_true",
            help="Enable verbose test runner output during receipt generation.",
        )
        write_parser.add_argument(
            "-q",
            "--quiet",
            action="store_true",
            help="Suppress receipt generation status line.",
        )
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

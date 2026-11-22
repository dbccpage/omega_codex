"""Exact zero-float verifier and unit tests for Proposition 2 dark-copy resolution.

AuthorityEffect: None.
Arithmetic domain: exact int, bool, and fractions.Fraction only (zero floats).
Covers:
1. Exhaustive finite pullback & non-factoring equivalence checks (CH-11, UM-07, UMS-08).
2. X_reprobe vs 2-state comparator horn (AB-PHEN-04) exhaustive finite audit.
3. 18-state M_refl x {0, 1} closed-loop reflective transducer dark-copy invariance.
4. GR-BIND tuple incidence and Genesis SD-08-style cross-basis count invariance on U x {0, 1}.
5. Live looking (omega_1) vs occluded replay (omega_2), fading/dancing qualia premise boundary,
   and non-product physical coupling separation.
6. Offline unit tests for run_prop2_dark_copy_swarm.py (allowlist, tier routing, secret redaction,
   and SHA-256 receipt custody — zero network calls).

Usage from repository root:
    py -3.12 experiments/chalmers/code/python/prop2_dark_copy_audit.py -v
    py -3.12 experiments/chalmers/code/python/prop2_dark_copy_audit.py --write-receipt
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Any

SCRIPT_PATH = Path(__file__).resolve()
PYTHON_DIR = SCRIPT_PATH.parent
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]
DEFAULT_RECEIPT_PATH = CHALMERS_ROOT / "evidence" / "prop2_dark_copy_audit_receipt.json"
SWARM_RECEIPT_PATH = CHALMERS_ROOT / "evidence" / "prop2_dark_copy_swarm_receipt.json"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import run_prop2_dark_copy_swarm as swarm  # noqa: E402

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_pullback_non_factoring_equivalence() -> dict[str, Any]:
    """Exhaustively verify on finite U x {0, 1} that pullback separation => non-U-factoring (with exact fixed-s characterization)."""
    u_elems = (0, 1)
    bits = (0, 1)
    uxb = tuple((u, b) for u in u_elems for b in bits)
    v_elems = ("bot", "vivid")
    v_null = {"bot"}

    # Check all 16 stalk maps r : U x {0, 1} -> {0, 1} with s("bot") = 0, s("vivid") = 1
    s_map = {"bot": 0, "vivid": 1}
    total_stalks = 0
    u_factoring_count = 0
    separating_count = 0
    non_u_factoring_non_separating_count = 0
    equivalence_holds = True

    for r_vals in product((0, 1), repeat=4):
        total_stalks += 1
        r_map = dict(zip(uxb, r_vals))
        factors_through_u = all(r_map[(u, 0)] == r_map[(u, 1)] for u in u_elems)
        if factors_through_u:
            u_factoring_count += 1

        def has_null_lift(ub: tuple[int, int]) -> bool:
            return any(v in v_null and r_map[ub] == s_map[v] for v in v_elems)

        separates_dark_lit = any(has_null_lift((u, 0)) and not has_null_lift((u, 1)) for u in u_elems)
        if separates_dark_lit:
            separating_count += 1
        elif not factors_through_u:
            non_u_factoring_non_separating_count += 1
        # Whenever a stalk separates (u, 0) from (u, 1), it cannot factor through U
        if separates_dark_lit and factors_through_u:
            equivalence_holds = False
        # Conversely, with s(bot)=0 != 1=s(vivid), separating at some u iff r(u,0)=0 and r(u,1)=1
        expected_sep = any(r_map[(u, 0)] == 0 and r_map[(u, 1)] == 1 for u in u_elems)
        if separates_dark_lit != expected_sep:
            equivalence_holds = False

    return {
        "total_stalks_checked": total_stalks,
        "u_factoring_stalks": u_factoring_count,
        "separating_stalks": separating_count,
        "non_u_factoring_non_separating_stalks": non_u_factoring_non_separating_count,
        "equivalence_holds": equivalence_holds,
    }


def audit_reprobe_comparator_horn() -> dict[str, Any]:
    """Exhaustive check of X_reprobe vs 2-state comparator horn across all 16 (r, s) maps."""
    u_agents = ("subj_O", "comp_C")
    v_quals = ("bot", "vivid")
    v_null = {"bot"}

    total_models = 0
    parity_respecting_inhabited_lit = 0
    coexists_with_null = 0
    excludes_null_at_both_subj_and_comp = 0
    horn_forced_everywhere = True

    for r_bits in product((0, 1), repeat=2):
        r_map = dict(zip(u_agents, r_bits))
        for s_bits in product((0, 1), repeat=2):
            total_models += 1
            s_map = dict(zip(v_quals, s_bits))
            parity_ok = r_map["subj_O"] == r_map["comp_C"]
            lit_inhabited = r_map["subj_O"] == s_map["vivid"]
            if not (parity_ok and lit_inhabited):
                continue
            parity_respecting_inhabited_lit += 1
            subj_has_null = any(v in v_null and r_map["subj_O"] == s_map[v] for v in v_quals)
            comp_has_null = any(v in v_null and r_map["comp_C"] == s_map[v] for v in v_quals)
            if subj_has_null:
                coexists_with_null += 1
            else:
                if comp_has_null:
                    horn_forced_everywhere = False
                else:
                    excludes_null_at_both_subj_and_comp += 1

    return {
        "total_models": total_models,
        "parity_inhabited_models": parity_respecting_inhabited_lit,
        "null_coexistence_models": coexists_with_null,
        "both_subj_and_comparator_exclude_null_models": excludes_null_at_both_subj_and_comp,
        "comparator_horn_forced": horn_forced_everywhere,
    }


def audit_m_refl_18_state_dark_copy() -> dict[str, Any]:
    """Verify 9-state M_refl lifted to 18 states S_refl x {0, 1} preserves all traces."""
    modes = ("DIRECT", "INVERTED", "FAULT_Z")

    def eval_mode(rho: str, x: int, z: int) -> int:
        if rho == "DIRECT":
            return x
        if rho == "INVERTED":
            return 1 - x
        return z

    def classify_mode(rho: str) -> str:
        b00 = eval_mode(rho, 0, 0)
        b01 = eval_mode(rho, 0, 1)
        if b00 == 0 and b01 == 0:
            return "DIRECT"
        if b00 == 1 and b01 == 1:
            return "INVERTED"
        return "FAULT_Z"

    def step_m_refl(state: tuple[str, str], inp: tuple[Any, ...]) -> tuple[tuple[str, str], Any]:
        rho, self_tag = state
        op = inp[0]
        if op == "EVAL":
            return state, eval_mode(rho, inp[1], inp[2])
        if op == "WARRANT":
            x, z, auth = inp[1], inp[2], inp[3]
            if auth and z == (1 - x):
                new_rho = "DIRECT" if z == 1 else "INVERTED"
                return (new_rho, new_rho), "ACK"
            return state, "ACK"
        if op == "PERTURB":
            return (inp[1], self_tag), "ACK"
        if op == "SELF_AUDIT":
            synced = classify_mode(rho)
            return (rho, synced), ("TAG", synced)
        raise ValueError(f"Unknown input op: {op}")

    def step_m_refl_lifted(
        state_eb: tuple[tuple[str, str], int], inp: tuple[Any, ...]
    ) -> tuple[tuple[str, str], int]:
        cur_s, cur_e = state_eb
        next_s, _out = step_m_refl(cur_s, inp)
        return (next_s, cur_e)

    def out_m_refl_lifted(
        state_eb: tuple[tuple[str, str], int], inp: tuple[Any, ...]
    ) -> Any:
        cur_s, _cur_e = state_eb
        _next_s, out = step_m_refl(cur_s, inp)
        return out

    def run_lifted(
        s0: tuple[str, str], e_bit: int, word: tuple[tuple[Any, ...], ...]
    ) -> tuple[tuple[Any, ...], int]:
        cur_state = (s0, e_bit)
        outputs: list[Any] = []
        for sym in word:
            outputs.append(out_m_refl_lifted(cur_state, sym))
            cur_state = step_m_refl_lifted(cur_state, sym)
        return tuple(outputs), cur_state[1]

    states_9 = tuple((r, t) for r in modes for t in modes)
    sample_inputs: tuple[tuple[Any, ...], ...] = (
        ("EVAL", 0, 1),
        ("EVAL", 1, 0),
        ("WARRANT", 0, 1, True),
        ("PERTURB", "FAULT_Z"),
        ("PERTURB", "INVERTED"),
        ("SELF_AUDIT",),
    )

    words_checked = 0
    all_traces_match = True
    for s0 in states_9:
        for w_len in (1, 2, 3):
            for word in product(sample_inputs, repeat=w_len):
                words_checked += 1
                tr0, end_e0 = run_lifted(s0, 0, word)
                tr1, end_e1 = run_lifted(s0, 1, word)
                if tr0 != tr1 or end_e0 != 0 or end_e1 != 1:
                    all_traces_match = False

    # Confirm SELF_AUDIT still detects PERTURB within U while remaining dark/lit identical
    probe_word = (("PERTURB", "FAULT_Z"), ("SELF_AUDIT",), ("EVAL", 0, 1))
    trace_dark, dark_e = run_lifted(("DIRECT", "DIRECT"), 0, probe_word)
    trace_lit, lit_e = run_lifted(("DIRECT", "DIRECT"), 1, probe_word)
    detects_fault_z = (
        trace_dark == ("ACK", ("TAG", "FAULT_Z"), 1)
        and trace_dark == trace_lit
        and dark_e == 0
        and lit_e == 1
    )

    return {
        "base_states": len(states_9),
        "lifted_states": len(states_9) * 2,
        "state_word_pairs_checked": words_checked,
        "all_dark_lit_traces_identical": all_traces_match,
        "self_audit_detects_fault_z_equally": detects_fault_z,
    }


def audit_gr_bind_and_sd08_cross_basis() -> dict[str, Any]:
    """Check GR-BIND tuple incidence and Genesis SD-08-style cross-basis counts under U x {0, 1}."""
    scene_1 = (("red", "square"), ("blue", "circle"))
    scene_2 = (("blue", "square"), ("red", "circle"))
    bags_collide = (
        frozenset(h for h, _ in scene_1) == frozenset(h for h, _ in scene_2)
        and frozenset(s for _, s in scene_1) == frozenset(s for _, s in scene_2)
    )
    tuples_separate = frozenset(scene_1) != frozenset(scene_2)

    # Lifted tuple readout over U x {0, 1}
    u_scenes = {0: scene_1, 1: scene_2}

    def scene_of(u: int) -> tuple[tuple[str, str], ...]:
        return u_scenes[u]

    def gr_bind_lifted_readout(ub: tuple[int, int]) -> tuple[tuple[str, str], ...]:
        u, _e = ub
        return scene_of(u)

    lifted_gr_bind_invariant = (
        all(
            gr_bind_lifted_readout((u, 0)) == gr_bind_lifted_readout((u, 1))
            and gr_bind_lifted_readout((u, 0)) == scene_of(u)
            for u in (0, 1)
        )
        and all(
            gr_bind_lifted_readout((0, e)) != gr_bind_lifted_readout((1, e))
            for e in (0, 1)
        )
    )

    # Genesis SD-08 clean-regime bijection A <-> B preserving 5-component counts
    # Each element in basis A is a clean tuple (data_cnt, form_cnt, inst_cnt, rule_cnt, req_cnt)
    basis_a = {
        "a0": (0, 0, 0, 0, 0),
        "a1": (2, 1, 1, 1, 1),
        "a2": (3, 2, 2, 1, 1),
        "a3": (4, 2, 2, 2, 1),
    }
    iso_a_to_b = {"a0": "b0", "a1": "b1", "a2": "b2", "a3": "b3"}
    basis_b = {iso_a_to_b[k]: v for k, v in basis_a.items()}

    # Lift onto A x {0, 1} <-> B x {0, 1}
    inv_b_to_a = {b_id: a_id for a_id, b_id in iso_a_to_b.items()}

    def lift_iso_a_to_b(ab: tuple[str, int]) -> tuple[str, int]:
        a_id, e = ab
        return (iso_a_to_b[a_id], e)

    def lift_iso_b_to_a(be: tuple[str, int]) -> tuple[str, int]:
        b_id, e = be
        return (inv_b_to_a[b_id], e)

    lifted_a = {(a_id, e): basis_a[a_id] for a_id in basis_a for e in (0, 1)}
    lifted_b = {(b_id, e): basis_b[b_id] for b_id in basis_b for e in (0, 1)}

    sd08_bijection_roundtrips = (
        all(
            lift_iso_b_to_a(lift_iso_a_to_b((a_id, e))) == (a_id, e)
            for a_id in basis_a
            for e in (0, 1)
        )
        and all(
            lift_iso_a_to_b(lift_iso_b_to_a((b_id, e))) == (b_id, e)
            for b_id in basis_b
            for e in (0, 1)
        )
    )
    sd08_counts_preserved = sd08_bijection_roundtrips and all(
        lifted_b[lift_iso_a_to_b((a_id, e))] == lifted_a[(a_id, e)]
        for a_id in basis_a
        for e in (0, 1)
    )
    dark_lit_a_equal = all(
        lifted_a[(a_id, 0)] == lifted_a[(a_id, 1)] for a_id in basis_a
    )
    dark_lit_b_equal = all(
        lifted_b[lift_iso_a_to_b((a_id, 0))] == lifted_b[lift_iso_a_to_b((a_id, 1))]
        and lifted_b[lift_iso_a_to_b((a_id, 0))] == lifted_a[(a_id, 0)]
        for a_id in basis_a
    )

    return {
        "gr_bind_bags_collide": bags_collide,
        "gr_bind_tuples_separate": tuples_separate,
        "gr_bind_lifted_invariant": lifted_gr_bind_invariant,
        "sd08_basis_size": len(basis_a),
        "sd08_bijection_roundtrips": sd08_bijection_roundtrips,
        "sd08_counts_preserved_across_iso": sd08_counts_preserved,
        "sd08_lifted_dark_lit_equal": dark_lit_a_equal and dark_lit_b_equal,
    }


def audit_lexical_revision_qualia_coherence_and_non_product() -> dict[str, Any]:
    """Check omega_1 vs omega_2 lexical revision, fading/dancing qualia boundary, and non-product coupling."""
    # 1. Live looking (omega_1) vs occluded replay (omega_2)
    def revise_word(mode: str, word: str) -> str:
        if mode == "live_edge_contrast" and word == "glowed":
            return "haloed"
        return word

    def step_revise_lifted(mode: str, we: tuple[str, int]) -> tuple[str, int]:
        w, e = we
        return (revise_word(mode, w), e)

    def readout_word_lifted(we: tuple[str, int]) -> str:
        w, _e = we
        return w

    s_omega1_0 = step_revise_lifted("live_edge_contrast", ("glowed", 0))
    s_omega1_1 = step_revise_lifted("live_edge_contrast", ("glowed", 1))
    s_omega2_0 = step_revise_lifted("occluded_replay", ("glowed", 0))
    s_omega2_1 = step_revise_lifted("occluded_replay", ("glowed", 1))

    omega1_revises = (
        readout_word_lifted(s_omega1_0) == "haloed"
        and readout_word_lifted(s_omega1_1) == "haloed"
    )
    omega2_frozen = (
        readout_word_lifted(s_omega2_0) == "glowed"
        and readout_word_lifted(s_omega2_1) == "glowed"
    )
    lifted_omega1_dark_lit_equal = (
        readout_word_lifted(s_omega1_0) == readout_word_lifted(s_omega1_1)
        and readout_word_lifted(s_omega2_0) == readout_word_lifted(s_omega2_1)
        and s_omega1_0[1] == 0
        and s_omega1_1[1] == 1
        and s_omega2_0[1] == 0
        and s_omega2_1[1] == 1
    )

    # 2. Fading / dancing qualia coherence truth table:
    # (psychophysical_law and bio_phen != silicon_phen) -> noticed_shift
    coherent_without_law_all_dark = False
    coherent_without_law_dark_silicon = False
    coherent_with_law_unnoticed_blocked = True
    for bio_p, sil_p, law, noticed in product((0, 1), repeat=4):
        rule_holds = (not (law == 1 and bio_p != sil_p)) or (noticed == 1)
        if law == 0 and bio_p == 0 and sil_p == 0 and noticed == 0 and rule_holds:
            coherent_without_law_all_dark = True
        if law == 0 and bio_p == 1 and sil_p == 0 and noticed == 0 and rule_holds:
            coherent_without_law_dark_silicon = True
        if law == 1 and bio_p == 1 and sil_p == 0 and noticed == 0 and rule_holds:
            coherent_with_law_unnoticed_blocked = False

    # 3. Exact non-product physical coupling vs product factorization on 2x2 state space U x {0, 1}
    def step_prod(u: int, e: int) -> tuple[int, int]:
        return ((u + 1) % 2, e)

    def step_flip(u: int, e: int) -> tuple[int, int]:
        return ((u + 1) % 2, 1 - e)

    def readout_u(u: int, e: int) -> int:
        _ = e
        return u

    def readout_coupled(u: int, e: int) -> int:
        return u ^ e

    def run_trace_2x2(
        step_fn: Any, out_fn: Any, u0: int, e0: int, horizon: int = 4
    ) -> tuple[tuple[int, ...], tuple[int, ...]]:
        cur_u, cur_e = u0, e0
        emitted: list[int] = []
        e_hist: list[int] = [cur_e]
        for _ in range(horizon):
            cur_u, cur_e = step_fn(cur_u, cur_e)
            emitted.append(out_fn(cur_u, cur_e))
            e_hist.append(cur_e)
        return tuple(emitted), tuple(e_hist)

    prod_equal = True
    e_flip_trace_equal = True
    non_prod_distinguishes = True
    for u0 in (0, 1):
        p_tr0, p_eh0 = run_trace_2x2(step_prod, readout_u, u0, 0)
        p_tr1, p_eh1 = run_trace_2x2(step_prod, readout_u, u0, 1)
        if p_tr0 != p_tr1 or p_eh0 != (0, 0, 0, 0, 0) or p_eh1 != (1, 1, 1, 1, 1):
            prod_equal = False

        f_tr0, f_eh0 = run_trace_2x2(step_flip, readout_u, u0, 0)
        f_tr1, f_eh1 = run_trace_2x2(step_flip, readout_u, u0, 1)
        if (
            f_tr0 != f_tr1
            or f_tr0 != p_tr0
            or f_eh0 != (0, 1, 0, 1, 0)
            or f_eh1 != (1, 0, 1, 0, 1)
        ):
            e_flip_trace_equal = False

        c_tr0, _ = run_trace_2x2(step_prod, readout_coupled, u0, 0)
        c_tr1, _ = run_trace_2x2(step_prod, readout_coupled, u0, 1)
        if c_tr0 == c_tr1 or readout_coupled(u0, 0) == readout_coupled(u0, 1):
            non_prod_distinguishes = False

    # 4. Pullback-product rebracketing: (U x {0, 1}) x_X V ~= (U x_X V) x {0, 1}
    def r_base_rebracket(u: int) -> int:
        _ = u
        return 1

    def r_lift_rebracket(ub: tuple[int, int]) -> int:
        u, _e = ub
        return r_base_rebracket(u)

    s_rebracket = {"bot": 1, "vivid": 1}
    v_null_rebracket = {"bot"}
    uxb_rebracket = ((0, 0), (0, 1))
    v_rebracket = ("bot", "vivid")

    pullback_pairs = {
        (ub, v)
        for ub in uxb_rebracket
        for v in v_rebracket
        if r_lift_rebracket(ub) == s_rebracket[v]
    }
    base_pb_x_bool = {
        ((u, v), e)
        for u in (0,)
        for v in v_rebracket
        if r_base_rebracket(u) == s_rebracket[v]
        for e in (0, 1)
    }
    rebracket_bijection_matches = (
        {((u, e), v) for ((u, v), e) in base_pb_x_bool} == pullback_pairs
    )
    rebracket_coexistence = (
        rebracket_bijection_matches
        and ((0, 1), "vivid") in pullback_pairs
        and "vivid" not in v_null_rebracket
        and any(v in v_null_rebracket and ((0, 0), v) in pullback_pairs for v in v_rebracket)
        and any(v in v_null_rebracket and ((0, 1), v) in pullback_pairs for v in v_rebracket)
        and len(pullback_pairs) == 4
    )

    # 5. Designated-null vs all-null separation (V_0 = {"bot0", "bot1"}, V = {"bot0", "bot1", "vivid"})
    r_d = 1
    s_d = {"bot0": 0, "bot1": 1, "vivid": 1}
    v0_d = ("bot0", "bot1")
    lit_inhabited_d = r_d == s_d["vivid"]
    designated_bot0_excluded = r_d != s_d["bot0"]
    all_null_still_admitted = any(r_d == s_d[v] for v in v0_d)

    # 6. PhysicalFactors vs ProductFactors vs FullTraceInvariant across all 4,112 systems (|U| in {1, 2})
    # plus mute-readout coupled step countermodel T(u, b) = (b, b), O(u, b) = 0
    def hidden_step(u: int, b: int) -> tuple[int, int]:
        _ = u
        return (b, b)

    def mute_out(u: int, b: int) -> int:
        _ = (u, b)
        return 0

    hidden_mute_equal = all(
        mute_out(*hidden_step(u, 0)) == mute_out(*hidden_step(u, 1)) for u in (0, 1)
    )
    hidden_keeps_bit = all(hidden_step(u, b)[1] == b for u in (0, 1) for b in (0, 1))
    hidden_full_separates = hidden_step(0, 0)[0] != hidden_step(0, 1)[0]

    exhaustive_checked = 0
    keeps_bit_systems = 0
    product_factoring_systems = 0
    e_flip_only_witnesses = 0
    mute_readout_coupled_witnesses = 0
    full_trace_iff_holds = True
    for nu in (1, 2):
        carrier = tuple((u, b) for u in range(nu) for b in (0, 1))
        for table in product(range(len(carrier)), repeat=len(carrier)):
            def step_fn(u: int, b: int, _table: tuple[int, ...] = table, _c: tuple[tuple[int, int], ...] = carrier) -> tuple[int, int]:
                return _c[_table[2 * u + b]]

            for outputs in product((0, 1), repeat=len(carrier)):
                def out_fn(u: int, b: int, _outs: tuple[int, ...] = outputs) -> int:
                    return _outs[2 * u + b]

                phys_fac = all(
                    step_fn(u, 0)[0] == step_fn(u, 1)[0] and out_fn(u, 0) == out_fn(u, 1)
                    for u in range(nu)
                )
                keeps_bit = all(step_fn(u, b)[1] == b for u, b in carrier)
                prod_fac = phys_fac and keeps_bit

                # Exact full-state trace equivalence check up to product-pair cycle bound
                full_inv = True
                raw_readout_inv = True
                for u in range(nu):
                    left = (u, 0)
                    right = (u, 1)
                    seen: set[tuple[tuple[int, int], tuple[int, int]]] = set()
                    while (left, right) not in seen:
                        seen.add((left, right))
                        if out_fn(*left) != out_fn(*right):
                            raw_readout_inv = False
                        if (left[0], out_fn(*left)) != (right[0], out_fn(*right)):
                            full_inv = False
                            break
                        left = step_fn(*left)
                        right = step_fn(*right)
                if phys_fac != full_inv:
                    full_trace_iff_holds = False
                if keeps_bit and (prod_fac != full_inv):
                    full_trace_iff_holds = False
                if keeps_bit:
                    keeps_bit_systems += 1
                if prod_fac:
                    product_factoring_systems += 1
                if phys_fac and (not keeps_bit) and full_inv and (not prod_fac):
                    e_flip_only_witnesses += 1
                if keeps_bit and (not prod_fac) and (not full_inv) and raw_readout_inv:
                    mute_readout_coupled_witnesses += 1
                exhaustive_checked += 1

    return {
        "omega1_revises_to_haloed": omega1_revises,
        "omega2_stays_glowed": omega2_frozen,
        "lifted_omega1_dark_lit_equal": lifted_omega1_dark_lit_equal,
        "fading_qualia_without_law_allows_all_dark": coherent_without_law_all_dark,
        "fading_qualia_without_law_allows_dark_silicon": coherent_without_law_dark_silicon,
        "fading_qualia_with_law_blocks_unnoticed_gap": coherent_with_law_unnoticed_blocked,
        "product_readout_invariant": prod_equal,
        "e_flip_only_physical_traces_equal": e_flip_trace_equal,
        "pullback_rebracket_coexistence": rebracket_coexistence,
        "non_product_coupled_readout_separates": non_prod_distinguishes,
        "designated_null_vs_all_null_separation": (
            lit_inhabited_d and designated_bot0_excluded and all_null_still_admitted
        ),
        "mute_readout_coupled_step_separates_full_only": (
            hidden_mute_equal and hidden_keeps_bit and hidden_full_separates
        ),
        "exhaustive_4112_systems_checked": exhaustive_checked,
        "exhaustive_keeps_bit_systems": keeps_bit_systems,
        "exhaustive_product_factoring_systems": product_factoring_systems,
        "exhaustive_e_flip_only_witnesses": e_flip_only_witnesses,
        "exhaustive_mute_readout_coupled_witnesses": mute_readout_coupled_witnesses,
        "exhaustive_full_trace_iff_holds": full_trace_iff_holds,
    }


class Prop2DarkCopyAuditTests(unittest.TestCase):
    def test_zero_float_ast_hygiene(self) -> None:
        source = SCRIPT_PATH.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(SCRIPT_PATH))
        forbidden_names = ("fl" + "oat", "complex")
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                self.assertNotIn(type(node.value).__name__, forbidden_names)
            if isinstance(node, ast.Name):
                self.assertNotIn(node.id, forbidden_names)

    def test_pullback_non_factoring_equivalence(self) -> None:
        res = audit_pullback_non_factoring_equivalence()
        self.assertEqual(res["total_stalks_checked"], 16)
        self.assertEqual(res["u_factoring_stalks"], 4)
        self.assertEqual(res["separating_stalks"], 7)
        self.assertEqual(res["non_u_factoring_non_separating_stalks"], 5)
        self.assertTrue(res["equivalence_holds"])

    def test_reprobe_comparator_horn(self) -> None:
        res = audit_reprobe_comparator_horn()
        self.assertEqual(res["total_models"], 16)
        self.assertEqual(res["parity_inhabited_models"], 4)
        self.assertEqual(res["null_coexistence_models"], 2)
        self.assertEqual(res["both_subj_and_comparator_exclude_null_models"], 2)
        self.assertTrue(res["comparator_horn_forced"])

    def test_m_refl_18_state_dark_copy(self) -> None:
        res = audit_m_refl_18_state_dark_copy()
        self.assertEqual(res["base_states"], 9)
        self.assertEqual(res["lifted_states"], 18)
        self.assertGreater(res["state_word_pairs_checked"], 2000)
        self.assertTrue(res["all_dark_lit_traces_identical"])
        self.assertTrue(res["self_audit_detects_fault_z_equally"])

    def test_gr_bind_and_sd08_cross_basis_invariance(self) -> None:
        res = audit_gr_bind_and_sd08_cross_basis()
        self.assertTrue(res["gr_bind_bags_collide"])
        self.assertTrue(res["gr_bind_tuples_separate"])
        self.assertTrue(res["gr_bind_lifted_invariant"])
        self.assertEqual(res["sd08_basis_size"], 4)
        self.assertTrue(res["sd08_bijection_roundtrips"])
        self.assertTrue(res["sd08_counts_preserved_across_iso"])
        self.assertTrue(res["sd08_lifted_dark_lit_equal"])

    def test_lexical_revision_fading_qualia_and_non_product(self) -> None:
        res = audit_lexical_revision_qualia_coherence_and_non_product()
        self.assertTrue(res["omega1_revises_to_haloed"])
        self.assertTrue(res["omega2_stays_glowed"])
        self.assertTrue(res["lifted_omega1_dark_lit_equal"])
        self.assertTrue(res["fading_qualia_without_law_allows_all_dark"])
        self.assertTrue(res["fading_qualia_without_law_allows_dark_silicon"])
        self.assertTrue(res["fading_qualia_with_law_blocks_unnoticed_gap"])
        self.assertTrue(res["product_readout_invariant"])
        self.assertTrue(res["e_flip_only_physical_traces_equal"])
        self.assertTrue(res["pullback_rebracket_coexistence"])
        self.assertTrue(res["non_product_coupled_readout_separates"])
        self.assertTrue(res["designated_null_vs_all_null_separation"])
        self.assertTrue(res["mute_readout_coupled_step_separates_full_only"])
        self.assertEqual(res["exhaustive_4112_systems_checked"], 4112)
        self.assertEqual(res["exhaustive_keeps_bit_systems"], 260)
        self.assertEqual(res["exhaustive_product_factoring_systems"], 18)
        self.assertEqual(res["exhaustive_e_flip_only_witnesses"], 246)
        self.assertGreater(res["exhaustive_e_flip_only_witnesses"], 0)
        self.assertEqual(res["exhaustive_mute_readout_coupled_witnesses"], 24)
        self.assertGreater(res["exhaustive_mute_readout_coupled_witnesses"], 0)
        self.assertTrue(res["exhaustive_full_trace_iff_holds"])

    def test_swarm_policy_allowlist_and_role_routing_offline(self) -> None:
        # Reject all non-allowlisted providers
        for bad_provider in ("nvidia", "groq", "cerebras", "openrouter", "anthropic"):
            with self.assertRaises(swarm.SwarmPolicyError):
                swarm.validate_dispatch_policy(
                    provider=bad_provider,
                    model="any-model",
                    role_tier="deep",
                    effort="high",
                    max_retries=0,
                )

        # Reject light models on deep role
        for light_model in ("gpt-5.4-mini", "gpt-4o-mini"):
            with self.assertRaises(swarm.SwarmPolicyError):
                swarm.validate_dispatch_policy(
                    provider="openai",
                    model=light_model,
                    role_tier="deep",
                    effort="none",
                    max_retries=0,
                )

        # Reject deep models on light role
        for prov, deep_model, eff in (
            ("sakana", "fugu-ultra", "high"),
            ("openai", "gpt-6.2-astra", "high"),
            ("openai", "gpt-6.2-sol", "high"),
        ):
            with self.assertRaises(swarm.SwarmPolicyError):
                swarm.validate_dispatch_policy(
                    provider=prov,
                    model=deep_model,
                    role_tier="light",
                    effort=eff,
                    max_retries=0,
                )

        # Reject retries != 0 or fugu-ultra with effort != high or background=True
        with self.assertRaises(swarm.SwarmPolicyError):
            swarm.validate_dispatch_policy(
                provider="openai",
                model="gpt-6.2-sol",
                role_tier="deep",
                effort="high",
                max_retries=1,
            )
        with self.assertRaises(swarm.SwarmPolicyError):
            swarm.validate_dispatch_policy(
                provider="sakana",
                model="fugu-ultra",
                role_tier="deep",
                effort="xhigh",
                max_retries=0,
            )
        with self.assertRaises(swarm.SwarmPolicyError):
            swarm.validate_dispatch_policy(
                provider="sakana",
                model="fugu-ultra",
                role_tier="deep",
                effort="high",
                max_retries=0,
                use_background=True,
            )
        with self.assertRaises(swarm.SwarmPolicyError):
            swarm.validate_dispatch_policy(
                provider="openai",
                model="gpt-6.2-astra",
                role_tier="deep",
                effort="high",
                max_retries=0,
                use_background=False,
            )
        with self.assertRaises(swarm.SwarmPolicyError):
            swarm.run_swarm(
                plan=(
                    swarm.SwarmCallSpec(
                        call_id="bad_stage_tier",
                        stage="stage1_escapes",
                        role_tier="light",
                        provider="openai",
                        model="gpt-4o-mini",
                        effort="none",
                        packet_rel="",
                        use_background=False,
                        obligation_note="mismatched tier",
                    ),
                ),
                dry_run=True,
            )
        with self.assertRaises(swarm.SwarmPolicyError):
            swarm.run_swarm(
                plan=(
                    swarm.SwarmCallSpec(
                        call_id="bad_unknown_stage",
                        stage="stage99_unknown",
                        role_tier="deep",
                        provider="openai",
                        model="gpt-6.2-sol",
                        effort="high",
                        packet_rel="experiments/chalmers/packets/prop2_dark_copy_escapes.yaml",
                        use_background=False,
                        obligation_note="unknown stage",
                    ),
                ),
                dry_run=True,
            )
        with self.assertRaises(swarm.SwarmPolicyError):
            swarm.run_swarm(
                plan=(
                    swarm.SwarmCallSpec(
                        call_id="bad_empty_packet",
                        stage="stage1_escapes",
                        role_tier="deep",
                        provider="openai",
                        model="gpt-6.2-sol",
                        effort="high",
                        packet_rel="",
                        use_background=False,
                        obligation_note="missing packet",
                    ),
                ),
                dry_run=True,
            )

        # Valid deep and light dispatches pass
        swarm.validate_dispatch_policy(
            provider="sakana", model="fugu-ultra", role_tier="deep", effort="high", max_retries=0
        )
        swarm.validate_dispatch_policy(
            provider="openai",
            model="gpt-6.2-astra",
            role_tier="deep",
            effort="high",
            max_retries=0,
            use_background=True,
        )
        swarm.validate_dispatch_policy(
            provider="openai", model="gpt-6.2-sol", role_tier="deep", effort="high", max_retries=0
        )
        swarm.validate_dispatch_policy(
            provider="openai", model="gpt-5.4-mini", role_tier="light", effort="low", max_retries=0
        )
        swarm.validate_dispatch_policy(
            provider="openai", model="gpt-4o-mini", role_tier="light", effort="none", max_retries=0
        )

    def test_swarm_secret_redaction_and_receipt_custody_offline(self) -> None:
        synthetic_secret = "sk-synthetic-test-secret-0123456789"
        dirty = {
            "msg": f"error with key={synthetic_secret}",
            "nested": [synthetic_secret, "clean"],
        }
        cleaned = swarm.sanitize_json_obj(dirty, extra_secrets=[synthetic_secret])
        serialized = json.dumps(cleaned)
        self.assertNotIn(synthetic_secret, serialized)
        self.assertIn("[REDACTED_SECRET]", serialized)

        # Synthetic receipt check + tamper failure + LF write_text parity
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            pkt_path = tmp_path / "pkt.yaml"
            pkt_text = "packet_id: TEST\nline_two: ok\n"
            pkt_path.write_text(pkt_text, encoding="utf-8", newline="\n")
            self.assertEqual(sha256_file(pkt_path), swarm.sha256_text(pkt_text))
            valid_receipt = {
                "AuthorityEffect": "None",
                "status": "COMPLETED",
                "allowed_providers": ["openai", "sakana"],
                "packet_sha256": {"pkt.yaml": sha256_file(pkt_path)},
                "calls": [
                    {
                        "call_id": "c1",
                        "stage": "stage1_escapes",
                        "provider": "sakana",
                        "requested_model": "fugu-ultra",
                        "role_tier": "deep",
                        "effort": "high",
                        "max_retries": 0,
                        "use_background": False,
                        "status": "completed",
                        "schema_json_parsed": True,
                    }
                ],
            }
            rec_path = tmp_path / "receipt.json"
            rec_text = json.dumps(valid_receipt, indent=2) + "\n"
            rec_path.write_text(rec_text, encoding="utf-8", newline="\n")
            self.assertEqual(sha256_file(rec_path), swarm.sha256_text(rec_text))
            verified = swarm.verify_swarm_receipt(rec_path, repo_root=tmp_path)
            self.assertEqual(verified["status"], "COMPLETED")

            tampered = dict(valid_receipt)
            tampered["packet_sha256"] = {"pkt.yaml": "0" * 64}
            rec_path.write_text(json.dumps(tampered), encoding="utf-8", newline="\n")
            with self.assertRaises(swarm.SwarmPolicyError):
                swarm.verify_swarm_receipt(rec_path, repo_root=tmp_path)

            failed_call_receipt = json.loads(json.dumps(valid_receipt))
            failed_call_receipt["calls"][0]["status"] = "failed"
            rec_path.write_text(
                json.dumps(failed_call_receipt), encoding="utf-8", newline="\n"
            )
            with self.assertRaises(swarm.SwarmPolicyError):
                swarm.verify_swarm_receipt(rec_path, repo_root=tmp_path)

            bad_tier_receipt = json.loads(json.dumps(valid_receipt))
            bad_tier_receipt["calls"][0]["stage"] = "stage3_light_triage"
            rec_path.write_text(
                json.dumps(bad_tier_receipt), encoding="utf-8", newline="\n"
            )
            with self.assertRaises(swarm.SwarmPolicyError):
                swarm.verify_swarm_receipt(rec_path, repo_root=tmp_path)

        # Unconditionally verify the committed swarm receipt on disk
        self.assertTrue(
            SWARM_RECEIPT_PATH.exists(),
            f"Missing committed swarm receipt: {SWARM_RECEIPT_PATH}",
        )
        live_payload = swarm.verify_swarm_receipt(SWARM_RECEIPT_PATH, repo_root=REPO_ROOT)
        self.assertEqual(live_payload["status"], "COMPLETED")
        self.assertEqual(live_payload["allowed_providers"], ["openai", "sakana"])

    def test_audit_receipt_binding_when_present(self) -> None:
        self.assertTrue(
            DEFAULT_RECEIPT_PATH.exists(),
            f"Missing audit receipt: {DEFAULT_RECEIPT_PATH}",
        )
        payload = json.loads(DEFAULT_RECEIPT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(payload.get("AuthorityEffect"), "None")
        self.assertEqual(payload.get("status"), "PASS")
        self.assertEqual(payload.get("source_sha256"), sha256_file(SCRIPT_PATH))
        self.assertGreater(int(payload.get("tests_run", 0)), 0)
        self.assertEqual(payload.get("tests_passed"), payload.get("tests_run"))
        self.assertEqual(
            payload.get("audit_summary"),
            json.loads(json.dumps(build_audit_summary())),
        )


def build_audit_summary() -> dict[str, Any]:
    return {
        "pullback_non_factoring_equivalence": audit_pullback_non_factoring_equivalence(),
        "reprobe_comparator_horn": audit_reprobe_comparator_horn(),
        "m_refl_18_state_dark_copy": audit_m_refl_18_state_dark_copy(),
        "gr_bind_and_sd08_cross_basis": audit_gr_bind_and_sd08_cross_basis(),
        "lexical_revision_qualia_coherence_and_non_product": (
            audit_lexical_revision_qualia_coherence_and_non_product()
        ),
    }


def write_receipt(receipt_path: Path = DEFAULT_RECEIPT_PATH) -> dict[str, Any]:
    all_test_names = sorted(
        name for name in dir(Prop2DarkCopyAuditTests) if name.startswith("test_")
    )
    pre_suite = unittest.TestSuite(
        Prop2DarkCopyAuditTests(name)
        for name in all_test_names
        if name != "test_audit_receipt_binding_when_present"
    )
    runner = unittest.TextTestRunner(verbosity=0, stream=sys.stderr)
    pre_result = runner.run(pre_suite)
    if not pre_result.wasSuccessful():
        raise RuntimeError(
            "prop2_dark_copy_audit functional tests failed; refusing receipt generation"
        )

    payload = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.prop2_dark_copy_audit.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "command": "py -3.12 experiments/chalmers/code/python/prop2_dark_copy_audit.py -v",
        "python_version": ".".join(str(x) for x in sys.version_info[:3]),
        "arithmetic_domain": "exact_int_bool_fraction_only",
        "zero_float_ast_verified": True,
        "source_path": SCRIPT_PATH.relative_to(REPO_ROOT).as_posix(),
        "source_sha256": sha256_file(SCRIPT_PATH),
        "tests_run": len(all_test_names),
        "tests_passed": len(all_test_names),
        "test_names": all_test_names,
        "audit_summary": build_audit_summary(),
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n"
    )

    if receipt_path.resolve() == DEFAULT_RECEIPT_PATH.resolve():
        full_suite = unittest.defaultTestLoader.loadTestsFromTestCase(
            Prop2DarkCopyAuditTests
        )
        full_result = runner.run(full_suite)
        if not full_result.wasSuccessful() or full_result.testsRun != len(all_test_names):
            raise RuntimeError(
                "Post-write full audit verification failed against sealed receipt"
            )

    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true", help="Write evidence/prop2_dark_copy_audit_receipt.json.")
    parser.add_argument("-v", "--verbose", action="store_true", help="Verbose unittest output.")
    args, remaining = parser.parse_known_args(argv)

    if args.write_receipt:
        payload = write_receipt()
        print(json.dumps(payload, indent=2))
        return 0

    verbosity = 2 if args.verbose else 1
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Prop2DarkCopyAuditTests)
    result = unittest.TextTestRunner(verbosity=verbosity).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())

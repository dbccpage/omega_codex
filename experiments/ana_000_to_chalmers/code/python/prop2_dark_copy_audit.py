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
    py -3.12 experiments/ana_000_to_chalmers/code/python/prop2_dark_copy_audit.py -v
    py -3.12 experiments/ana_000_to_chalmers/code/python/prop2_dark_copy_audit.py --write-receipt
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib
import importlib.util
import json
import re
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from fractions import Fraction
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Any

SCRIPT_PATH = Path(__file__).resolve()
PYTHON_DIR = SCRIPT_PATH.parent
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]
DEFAULT_RECEIPT_PATH = CHALMERS_ROOT / "evidence" / "prop2_dark_copy_audit_receipt.json"
SWARM_RECEIPT_PATH = CHALMERS_ROOT / "evidence" / "prop2_dark_copy_swarm_receipt.json"


def _load_sibling(mod_name: str) -> ModuleType:
    for key in (f"experiments.chalmers.code.python.{mod_name}", mod_name):
        existing = sys.modules.get(key)
        if existing is not None:
            return existing
    try:
        return importlib.import_module(f"experiments.chalmers.code.python.{mod_name}")
    except ImportError:
        pass
    mod_path = PYTHON_DIR / f"{mod_name}.py"
    spec = importlib.util.spec_from_file_location(mod_name, mod_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(mod_name, None)
        raise
    return mod


swarm = _load_sibling("run_prop2_dark_copy_swarm")
_sa_mod = _load_sibling("self_awareness_revision_audit")
RULE_FAULT_Z = _sa_mod.RULE_FAULT_Z
SIGMA_6 = _sa_mod.SIGMA_6
build_reflective_and_mimic_systems = _sa_mod.build_reflective_and_mimic_systems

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
    excluding_dark_retaining_lit_null_count = 0
    lit_nonnull_with_both_null_excluded_count = 0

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
        for bit in bits:
            separates = any(
                has_null_lift((u, bit)) and not has_null_lift((u, 1 - bit)) for u in u_elems
            )
            expected = any(r_map[(u, bit)] == 0 and r_map[(u, 1 - bit)] == 1 for u in u_elems)
            if separates != expected or (separates and factors_through_u):
                equivalence_holds = False
            if bit == 1 and separates:
                excluding_dark_retaining_lit_null_count += 1

        # A compatible non-null lift at the lit bit need not separate null availability.
        if any(
            not has_null_lift((u, 0))
            and not has_null_lift((u, 1))
            and r_map[(u, 1)] == s_map["vivid"]
            for u in u_elems
        ):
            lit_nonnull_with_both_null_excluded_count += 1

    # Negative control: unreachable null-bot s_const = {"bot": 2, "vivid": 0} never separates null availability even on non-factoring r_map
    s_const = {"bot": 2, "vivid": 0}
    const_s_separating = 0
    for r_vals in product((0, 1), repeat=4):
        r_map_c = dict(zip(uxb, r_vals))
        if any(
            any(v in v_null and r_map_c[(u, 0)] == s_const[v] for v in v_elems)
            and not any(v in v_null and r_map_c[(u, 1)] == s_const[v] for v in v_elems)
            for u in u_elems
        ):
            const_s_separating += 1

    return {
        "total_stalks_checked": total_stalks,
        "u_factoring_stalks": u_factoring_count,
        "separating_stalks": separating_count,
        "non_u_factoring_non_separating_stalks": non_u_factoring_non_separating_count,
        "equivalence_holds": equivalence_holds,
        "excluding_dark_retaining_lit_null_count": excluding_dark_retaining_lit_null_count,
        "lit_nonnull_with_both_null_excluded_count": lit_nonnull_with_both_null_excluded_count,
        "constant_s_map_separating_stalks": const_s_separating,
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
    """Check the product lift of the existing 108-transition reflective machine."""
    machine = build_reflective_and_mimic_systems()["reflective_system"]

    def run_lifted(s0, bit: int, word):
        state = (s0, bit)
        outputs = []
        for sym in word:
            next_state, out = machine.transitions[state[0], sym]
            state = (next_state, state[1])
            outputs.append(out)
        return state, tuple(outputs)

    words_checked = 0
    all_traces_match = True
    for start in machine.states:
        for length in (1, 2, 3):
            for word in product(SIGMA_6, repeat=length):
                words_checked += 1
                expected_outputs = []
                end = start
                for sym in word:
                    end, out = machine.transitions[end, sym]
                    expected_outputs.append(out)
                for bit in (0, 1):
                    result = run_lifted(start, bit, word)
                    if result != ((end, bit), tuple(expected_outputs)):
                        all_traces_match = False

    probe_word = (("PERTURB", RULE_FAULT_Z), ("SELF_AUDIT",), ("EVAL", 0, 1))
    detects_fault_z = all(
        run_lifted(machine.initial_state, bit, probe_word)
        == (((RULE_FAULT_Z, RULE_FAULT_Z), bit), (None, None, (1, RULE_FAULT_Z)))
        for bit in (0, 1)
    )
    return {
        "base_states": len(machine.states),
        "input_symbols": len(SIGMA_6),
        "base_transitions": len(machine.transitions),
        "lifted_states": len(machine.states) * 2,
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
    distinct_a_counts = len(set(basis_a.values())) == len(basis_a)
    if not distinct_a_counts:
        raise ValueError("SD-08 basis_a entries must all carry distinct 5-component count tuples")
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
                prod_fac = all(
                    step_fn(u, b) == (step_fn(u, 0)[0], b) and out_fn(u, b) == out_fn(u, 0)
                    for u, b in carrier
                )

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
                        left = step_fn(*left)
                        right = step_fn(*right)
                if phys_fac != full_inv or prod_fac != (phys_fac and keeps_bit):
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

    def test_pullback_non_factoring_equivalence(self) -> None:
        res = audit_pullback_non_factoring_equivalence()
        self.assertEqual(res["total_stalks_checked"], 16)
        self.assertEqual(res["u_factoring_stalks"], 4)
        self.assertEqual(res["separating_stalks"], 7)
        self.assertEqual(res["non_u_factoring_non_separating_stalks"], 5)
        self.assertTrue(res["equivalence_holds"])
        self.assertEqual(res["excluding_dark_retaining_lit_null_count"], 7)
        self.assertEqual(res["lit_nonnull_with_both_null_excluded_count"], 7)
        self.assertEqual(res["constant_s_map_separating_stalks"], 0)
        self.assertEqual(
            res["separating_stalks"] + res["u_factoring_stalks"] + res["non_u_factoring_non_separating_stalks"],
            16,
        )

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
        self.assertEqual(res["input_symbols"], 12)
        self.assertEqual(res["base_transitions"], 108)
        self.assertEqual(res["state_word_pairs_checked"], 16_956)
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

    def test_adaptive_2input_protocol_physical_factors_iff_full_trace_invariant(self) -> None:
        """Finite |I|=2 multi-input adaptive protocol check for PhysicalFactors <-> FullTraceInvariant."""
        u_space = (0, 1)
        inputs = (0, 1)

        def _full_trace_invariant_2in(step_fn, out_fn) -> bool:
            for u0 in u_space:
                for inp_seq in product(inputs, repeat=3):
                    s0, s1 = (u0, 0), (u0, 1)
                    for inp in inp_seq:
                        o0, o1 = out_fn(inp, *s0), out_fn(inp, *s1)
                        if (s0[0], o0) != (s1[0], o1):
                            return False
                        s0, s1 = step_fn(inp, *s0), step_fn(inp, *s1)
                    if s0[0] != s1[0]:
                        return False
            return True

        # Witness A: Physically factoring 2-input protocol (e flips on inp=1)
        def step_fac(inp: int, u: int, e: int) -> tuple[int, int]:
            return ((u ^ inp) & 1, e ^ inp)

        def out_fac(inp: int, u: int, _e: int) -> int:
            return u ^ inp

        # Witness B: Hidden-state e-coupled 2-input protocol (identical on inp=0, diverges on inp=1)
        def step_coupled(inp: int, u: int, e: int) -> tuple[int, int]:
            return (((u ^ e) if inp == 1 else u), e)

        def out_coupled(inp: int, u: int, _e: int) -> int:
            return u ^ inp

        self.assertTrue(_full_trace_invariant_2in(step_fac, out_fac))
        self.assertFalse(_full_trace_invariant_2in(step_coupled, out_coupled))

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
                        packet_rel="experiments/ana_000_to_chalmers/packets/prop2_dark_copy_escapes.yaml",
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
            synthetic_secret: "redact keys as well",
        }
        cleaned = swarm.sanitize_json_obj(dirty, extra_secrets=[synthetic_secret])
        serialized = json.dumps(cleaned)
        self.assertNotIn(synthetic_secret, serialized)
        self.assertIn("[REDACTED_SECRET]", serialized)

        # Negative controls replay the real eight-call metadata in a scratch tree.
        archived = swarm.verify_swarm_receipt(SWARM_RECEIPT_PATH, repo_root=REPO_ROOT)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            for rel in archived["packet_sha256"]:
                target = tmp_path / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes((REPO_ROOT / rel).read_bytes())
            rec_path = tmp_path / "receipt.json"

            def verify(data):
                rec_path.write_text(json.dumps(data), encoding="utf-8", newline="\n")
                return swarm.verify_swarm_receipt(rec_path, repo_root=tmp_path)

            self.assertEqual(verify(archived)["call_count"], 8)
            for mutation in ("missing_call", "duplicated_call", "missing_packet", "bad_digest", "wrong_tier"):
                with self.subTest(mutation=mutation):
                    altered = json.loads(json.dumps(archived))
                    if mutation == "missing_call":
                        altered["calls"].pop()
                    elif mutation == "duplicated_call":
                        altered["calls"][1] = altered["calls"][0]
                    elif mutation == "missing_packet":
                        altered["packet_sha256"].pop(next(iter(altered["packet_sha256"])))
                    elif mutation == "bad_digest":
                        altered["calls"][0]["raw_output_sha256"] = "invalid"
                    else:
                        altered["calls"][0]["role_tier"] = "light"
                    with self.assertRaises(swarm.SwarmPolicyError):
                        verify(altered)

            raw = tmp_path / archived["raw_runs_dir"] / archived["calls"][0]["call_id"] / "raw_output.txt"
            raw.parent.mkdir(parents=True)
            raw.write_text("Substituted output", encoding="utf-8")
            with self.assertRaisesRegex(swarm.SwarmPolicyError, "raw_output.txt SHA-256 mismatch"):
                verify(archived)
            raw.unlink()

            packet = tmp_path / next(iter(archived["packet_sha256"]))
            packet.write_bytes(packet.read_bytes() + b"# changed\n")
            with self.assertRaisesRegex(swarm.SwarmPolicyError, "Packet SHA-256 mismatch"):
                verify(archived)

        schema = {"type": "object", "properties": {"checked": {"type": "boolean"}}, "required": ["checked"]}
        self.assertTrue(swarm._parse_json_output('{"checked": true}', schema)[0])
        self.assertFalse(swarm._parse_json_output('{}', schema)[0])

    def test_audit_receipt_binding_when_present(self) -> None:
        self.assertTrue(
            DEFAULT_RECEIPT_PATH.exists(),
            f"Missing audit receipt: {DEFAULT_RECEIPT_PATH}",
        )
        verify_receipt_file(DEFAULT_RECEIPT_PATH)

    def test_write_receipt_custom_path_with_stale_default(self) -> None:
        global DEFAULT_RECEIPT_PATH
        orig_default = DEFAULT_RECEIPT_PATH
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_root = Path(tmp_dir)
            stale_path = tmp_root / "stale_default.json"
            stale_path.write_text('{"status": "BROKEN"}\n', encoding="utf-8", newline="\n")
            custom_out = tmp_root / "custom_prop2_receipt.json"
            DEFAULT_RECEIPT_PATH = stale_path
            try:
                written = write_receipt(custom_out)
            finally:
                DEFAULT_RECEIPT_PATH = orig_default
            self.assertEqual(written["status"], "PASS")
            verify_receipt_file(custom_out)
            self.assertNotIn(b"\r", custom_out.read_bytes())


_RECEIPT_REPLAY_ONLY_TESTS = frozenset(
    {
        "test_audit_receipt_binding_when_present",
        "test_write_receipt_custom_path_with_stale_default",
    }
)


def _discover_test_partition() -> tuple[list[str], list[str], list[str]]:
    all_names = sorted(
        name for name in dir(Prop2DarkCopyAuditTests) if name.startswith("test_")
    )
    if not _RECEIPT_REPLAY_ONLY_TESTS.issubset(all_names):
        raise RuntimeError("Missing declared replay-only tests")
    gen_names = [n for n in all_names if n not in _RECEIPT_REPLAY_ONLY_TESTS]
    replay_names = [n for n in all_names if n in _RECEIPT_REPLAY_ONLY_TESTS]
    return all_names, gen_names, replay_names


def _has_raw_host_path(cmd: str, repo_root: Path) -> bool:
    if str(repo_root) in cmd or repo_root.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def verify_receipt_file(receipt_path: Path) -> None:
    if not receipt_path.is_file():
        raise ValueError(f"Missing Prop2 audit receipt: {receipt_path}")
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"CR byte detected in {receipt_path}")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if (
        payload.get("AuthorityEffect") != "None"
        or payload.get("schema") != "omega_codex.chalmers.prop2_dark_copy_audit.v1"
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
            raise ValueError(f"Receipt {receipt_path} contains legacy key {legacy_key!r}")
    rel_src = SCRIPT_PATH.relative_to(REPO_ROOT).as_posix()
    expected_replay_cmd = f"py -3.12 {rel_src} -v"
    expected_gen_prefix = f"py -3.12 {rel_src} --write-receipt "
    if payload.get("command") != expected_replay_cmd:
        raise ValueError(f"Receipt {receipt_path} command mismatch")
    gen_cmd = payload.get("generation_command")
    if (
        not isinstance(gen_cmd, str)
        or not gen_cmd.startswith(expected_gen_prefix)
        or not gen_cmd[len(expected_gen_prefix) :].strip()
        or _has_raw_host_path(gen_cmd, REPO_ROOT)
    ):
        raise ValueError(f"Receipt {receipt_path} generation_command invalid")
    if payload.get("source_path") != rel_src:
        raise ValueError(f"Receipt {receipt_path} source_path mismatch")
    if payload.get("source_sha256") != sha256_file(SCRIPT_PATH):
        raise ValueError(f"Receipt {receipt_path} source_sha256 mismatch")

    all_names, gen_names, replay_names = _discover_test_partition()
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
        or type(replay_info.get("total_test_count")) is not int
        or replay_info.get("total_test_count") != len(all_names)
        or type(replay_info.get("replay_only_test_count")) is not int
        or replay_info.get("replay_only_test_count") != len(replay_names)
        or replay_info.get("replay_only_test_names") != replay_names
        or replay_info.get("all_test_names") != all_names
    ):
        raise ValueError(f"Receipt {receipt_path} full_suite_replay mismatch")
    if payload.get("audit_summary") != json.loads(json.dumps(build_audit_summary())):
        raise ValueError(f"Receipt {receipt_path} audit_summary mismatch")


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
    rel_src = SCRIPT_PATH.relative_to(REPO_ROOT).as_posix()
    all_names, gen_names, replay_names = _discover_test_partition()
    pre_suite = unittest.TestSuite(Prop2DarkCopyAuditTests(name) for name in gen_names)
    runner = unittest.TextTestRunner(verbosity=0, stream=sys.stderr)
    pre_result = runner.run(pre_suite)
    if not pre_result.wasSuccessful() or pre_result.skipped or pre_result.testsRun != len(gen_names):
        raise RuntimeError(
            "prop2_dark_copy_audit functional tests failed; refusing receipt generation"
        )

    try:
        rel_out = receipt_path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        rel_out = "<custom_path>"

    payload = {
        "AuthorityEffect": "None",
        "schema": "omega_codex.chalmers.prop2_dark_copy_audit.v1",
        "status": "PASS",
        "checked_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "generation_command": f"py -3.12 {rel_src} --write-receipt {rel_out}",
        "command": f"py -3.12 {rel_src} -v",
        "python_version": ".".join(str(x) for x in sys.version_info[:3]),
        "arithmetic_domain": "exact_int_bool_fraction_only",
        "zero_float_ast_verified": True,
        "source_path": rel_src,
        "source_sha256": sha256_file(SCRIPT_PATH),
        "generation_tests_run": len(gen_names),
        "generation_tests_passed": len(gen_names),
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
        help="Write AB-PHEN-12 audit receipt JSON (default: evidence/prop2_dark_copy_audit_receipt.json).",
    )
    parser.add_argument("-v", "--verbose", action="store_true", help="Verbose unittest output.")
    args = parser.parse_args(argv)

    if args.write_receipt is not None:
        dest = Path(args.write_receipt)
        payload = write_receipt(dest)
        print(json.dumps(payload, indent=2))
        return 0

    verbosity = 2 if args.verbose else 1
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Prop2DarkCopyAuditTests)
    result = unittest.TextTestRunner(verbosity=verbosity).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())

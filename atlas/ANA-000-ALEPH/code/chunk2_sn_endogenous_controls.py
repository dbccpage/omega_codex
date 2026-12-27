"""Deterministic finite controls and countermodels for Chapters 3-4 (`S(n)`, capacity, horizon, endogenous).

Python standard library only, zero mocks/stubs. Mirrors `GenesisAtlas.Ch03` and
`GenesisAtlas.Ch04` and tests bounded refutations and structural obstructions.
"""

from __future__ import annotations

from itertools import product
from typing import Callable

CARRIER_CARD: tuple[int, ...] = (0, 1, 2, 2, 4, 5, 6)


# ---------------------------------------------------------------------------
# Ch. 3.1–3.3: Sense (a) / (b) / Tower Separation & Mandatory Refutations
# ---------------------------------------------------------------------------


def unconstrained_section_lift(stage: int, tag: str, payload: int = 0) -> tuple[str, int, int]:
    """Pre-repair lift mapping both `ground` and `non_descent` to `(lift, stage, 0)`."""
    if tag == "supplied":
        return ("lift", stage, payload)
    return ("lift", stage, 0)


def retraction_down_map(p: tuple[str, ...]) -> tuple[str, tuple[str, int]]:
    if p[0] == "lift":
        payload = int(p[2])
        if payload == 0:
            return ("accepted", ("ground", 0))
        return ("accepted", ("supplied", payload))
    return ("accepted", (p[0], 0))


def repaired_section_lift(stage: int, tag: str, payload: int = 0) -> tuple[str, int, int]:
    """Repaired tagged lift retaining `non_descent` off the old image."""
    if tag == "ground":
        return ("lift_ground", stage, 0)
    if tag == "supplied":
        return ("lift_supplied", stage, payload)
    return ("lift_nondescent", stage, 0)


def repaired_retraction_down(p: tuple[str, int, int]) -> tuple[str, tuple[str, int]]:
    kind, _, payload = p
    if kind == "lift_ground":
        return ("accepted", ("ground", 0))
    if kind == "lift_supplied":
        return ("accepted", ("supplied", payload))
    return ("accepted", ("non_descent", 0))


def base_card(g: int) -> int:
    return 1 + g + 3 * g * g


def check_sense_three_way_separation(max_g: int = 200) -> dict[str, object]:
    """Verify Sense (a) refusal-token loss, Sense (b) fin pigeonhole, and Table B refutations."""
    lost = retraction_down_map(unconstrained_section_lift(0, "non_descent"))
    repaired = repaired_retraction_down(repaired_section_lift(0, "non_descent"))

    # AnswerTransport |Q|^(|B|-|A|) for |Q|=2, |A|=1, |B|=3
    transport_extensions = [
        f for f in product((False, True), repeat=3) if f[0] is False
    ]

    # Fin 26 -> Fin 2 collision witness (prefix 0,1,2 in Fin 3 -> Fin 2 must collide)
    f26_example = tuple(i % 2 for i in range(26))
    f26_collision = (f26_example[0] == f26_example[2])

    # Table B refutations: TFQ-0520 pi0 jump & SnCarrier 1 + g + 3g^2 mismatch
    sn_pi0 = [0 if n == 0 else 1 for n in range(5)]
    stage0_matches = [g for g in range(max_g) if CARRIER_CARD[0] == base_card(g)]
    stage2_matches = [g for g in range(max_g) if CARRIER_CARD[2] == base_card(g)]

    return {
        "unconstrained_nondescent_roundtrip": lost,
        "repaired_nondescent_roundtrip": repaired,
        "transport_extension_count": len(transport_extensions),
        "f26_to_f2_collision_at_0_2": f26_collision,
        "sn_pi0_0_ne_1": sn_pi0[0] != sn_pi0[1],
        "stage0_base_card_matches": stage0_matches,
        "stage2_base_card_matches": stage2_matches,
    }


# ---------------------------------------------------------------------------
# Ch. 3.4: Pigeonhole Capacity & Frugal Exponential Backlog
# ---------------------------------------------------------------------------


def count_injections(dom: int, cod: int) -> int:
    return sum(
        1 for f in product(range(cod), repeat=dom) if len(set(f)) == dom
    )


def check_capacity_and_backlog(max_n: int = 8) -> dict[str, object]:
    """Check finite pigeonhole impossibility and frugal debt table `U(n) = 2^n - n`."""
    inj_3_to_2 = count_injections(3, 2)
    inj_4_to_3 = count_injections(4, 3)
    inj_2_to_2 = count_injections(2, 2)

    backlog = [2**n - n for n in range(max_n + 1)]
    deltas = [backlog[n + 1] - backlog[n] for n in range(max_n)]
    expected_deltas = [2**n - 1 for n in range(max_n)]

    return {
        "inj_3_to_2": inj_3_to_2,
        "inj_4_to_3": inj_4_to_3,
        "inj_2_to_2": inj_2_to_2,
        "backlog_all_positive": all(u >= 1 for u in backlog),
        "deltas_match_2n_minus_1": deltas == expected_deltas,
        "backlog_0_to_8": backlog,
    }


# ---------------------------------------------------------------------------
# Ch. 4.1–4.2: Lookahead Horizon & One-Copy Bit-Erasing Disturbance
# ---------------------------------------------------------------------------


def horizon_step(horizon: int, state: tuple[bool, int]) -> tuple[bool, tuple[bool, int]]:
    """Observe `(rep, next_state)` for `horizonSys(horizon)`."""
    b, k = state
    rep = b if k >= horizon + 1 else False
    return rep, (b, k + 1)


def _all_unary_trees_resolve_horizon(horizon: int, depth: int) -> bool:
    """Return True if any depth-`depth` unary-action adaptive tree distinguishes `(False, 0)` vs `(True, 0)`."""
    # Because `rep` is Boolean, a unary-action strategy of depth `d` inspects `rep(0), ..., rep(d)`
    def trace(b: bool) -> tuple[bool, ...]:
        s = (b, 0)
        reps: list[bool] = []
        for _ in range(depth + 1):
            r, s = horizon_step(horizon, s)
            reps.append(r)
        return tuple(reps)

    return trace(False) != trace(True)


def disturb_reply_step(
    state: tuple[bool, bool], action: bool, erase: bool = True
) -> tuple[bool, tuple[bool, bool]]:
    """Read bit `action`; when `erase=True`, destroy the complementary bit."""
    if not action:
        rep = state[0]
        next_state = (state[0], False) if erase else state
    else:
        rep = state[1]
        next_state = (False, state[1]) if erase else state
    return rep, next_state


def _enumerate_bool_trees(depth: int) -> list[tuple[object, ...]]:
    """Enumerate all `ReplyTree Bool Bool Bool depth` syntax trees."""
    if depth == 0:
        return [("done", False), ("done", True)]
    sub = _enumerate_bool_trees(depth - 1)
    trees: list[tuple[object, ...]] = []
    for a in (False, True):
        for kf in sub:
            for kt in sub:
                trees.append(("ask", a, kf, kt))
    return trees


def _eval_bool_tree(
    tree: tuple[object, ...],
    state: tuple[bool, bool],
    stepper: Callable[[tuple[bool, bool], bool], tuple[bool, tuple[bool, bool]]],
) -> bool:
    if tree[0] == "done":
        return bool(tree[1])
    _, action, kf, kt = tree
    rep, next_state = stepper(state, bool(action))
    branch = kt if rep else kf
    return _eval_bool_tree(branch, next_state, stepper)


def check_horizon_and_disturbance() -> dict[str, object]:
    """Check strict horizon separation `T = 0..4` and one-copy XOR obstruction."""
    horizon_results = {
        T: {
            "depth_T_resolves": _all_unary_trees_resolve_horizon(T, T),
            "depth_T_plus_1_resolves": _all_unary_trees_resolve_horizon(T, T + 1),
        }
        for T in range(5)
    }

    bit_pairs = [(a, b) for a in (False, True) for b in (False, True)]
    # Exhaustively enumerate depth-1 and depth-2 ReplyTrees (1 + 2^2 + 2*(16^2)? Depth 1 = 8, Depth 2 = 2*8*8 = 128 trees)
    depth2_trees = _enumerate_bool_trees(2)
    xor_solvers_disturb = [
        t
        for t in depth2_trees
        if all(
            _eval_bool_tree(t, st, lambda s, a: disturb_reply_step(s, a, erase=True))
            == (st[0] != st[1])
            for st in bit_pairs
        )
    ]
    xor_solvers_nondisturb = [
        t
        for t in depth2_trees
        if all(
            _eval_bool_tree(t, st, lambda s, a: disturb_reply_step(s, a, erase=False))
            == (st[0] != st[1])
            for st in bit_pairs
        )
    ]

    # Pairwise detectability on all 6 distinct pairs
    pairs_separated = sum(
        1
        for i in range(4)
        for j in range(i + 1, 4)
        if any(
            disturb_reply_step(bit_pairs[i], a, True)[0]
            != disturb_reply_step(bit_pairs[j], a, True)[0]
            for a in (False, True)
        )
    )

    return {
        "horizon_results": horizon_results,
        "depth2_tree_count": len(depth2_trees),
        "xor_solvers_disturb_count": len(xor_solvers_disturb),
        "xor_solvers_nondisturb_count": len(xor_solvers_nondisturb),
        "distinct_pairs_separated_by_1_action": pairs_separated,
    }


# ---------------------------------------------------------------------------
# Ch. 4.3: Endogenous Self-Improvement vs. Structural Limits & Mirror Pooling
# ---------------------------------------------------------------------------


def ambient_step(
    state: tuple[bool, bool, bool], act: str
) -> tuple[bool | None, tuple[bool, bool, bool]]:
    a, b, cal = state
    if act == "probe":
        return None, state
    if act == "build":
        return True, (a, b, True)
    if act == "inspectA":
        return (a if cal else None), state
    if act == "inspectB":
        return (b if cal else None), state
    raise ValueError(f"Unknown act: {act}")


def check_endogenous_and_mirror() -> dict[str, object]:
    """Verify build unlocks targetA across 8 states while targetB survives all 3-action policies."""
    all_states = list(product((False, True), repeat=3))

    def sim_seq(state: tuple[bool, bool, bool], seq: tuple[str, ...]) -> tuple[bool | None, ...]:
        cur = state
        obs: list[bool | None] = []
        for act in seq:
            r, cur = ambient_step(cur, act)
            obs.append(r)
        return tuple(obs)

    # Without `build` (`probe`/`inspectA`), every depth<=3 sequence blinds (False,b,False) vs (True,b,False)
    no_build_acts = ("probe", "inspectA")
    no_build_seqs = [
        seq for length in range(1, 4) for seq in product(no_build_acts, repeat=length)
    ]
    no_build_separates_a = any(
        sim_seq((False, False, False), seq) != sim_seq((True, False, False), seq)
        for seq in no_build_seqs
    )

    # Legal `build` + `inspectA` recovers targetA across all 8 states
    build_recover_a_all8 = all(
        sim_seq(st, ("build", "inspectA"))[-1] is st[0] for st in all_states
    )

    # Including `build` + `inspectA`, NO depth<=3 sequence over `("probe","build","inspectA")` distinguishes targetB
    ambient_acts = ("probe", "build", "inspectA")
    all_seqs = [
        seq for length in range(1, 4) for seq in product(ambient_acts, repeat=length)
    ]
    any_seq_separates_b = any(
        sim_seq((a, False, cal), seq) != sim_seq((a, True, cal), seq)
        for a in (False, True)
        for cal in (False, True)
        for seq in all_seqs
    )

    # Positive control when `inspectB` is added
    with_inspect_b_recovers = all(
        sim_seq(st, ("build", "inspectB"))[-1] is st[1] for st in all_states
    )

    # Mirror pooling vs transverse channel
    mirror_states = list(product((False, True), repeat=2))
    echo_images = {st[0] for st in mirror_states}
    transverse_images = {(st[0], st[1]) for st in mirror_states}

    return {
        "no_build_separates_a": no_build_separates_a,
        "build_recover_a_all8": build_recover_a_all8,
        "any_seq_separates_b_without_inspectB": any_seq_separates_b,
        "with_inspectB_recovers_all8": with_inspect_b_recovers,
        "echo_image_count": len(echo_images),
        "transverse_image_count": len(transverse_images),
    }


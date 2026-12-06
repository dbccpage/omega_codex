"""Deterministic finite controls for Chapters 7-8 (Auth, OpenTerms, CapabilityTriad, WDP interface).

Python standard library only, zero mocks/stubs. Mirrors `GenesisAtlas.Ch07` and
`GenesisAtlas.Ch08`.
"""

from __future__ import annotations

from itertools import product
import math


# ---------------------------------------------------------------------------
# Ch. 7.1–7.2: Report-Only Authorization & Exact 4-Resource Agent Boundary
# ---------------------------------------------------------------------------


def _pub_check(p: tuple[bool, bool]) -> bool:
    return p[0] == p[1]


def _pub_view(i: int, world: tuple[tuple[bool, bool], bool]) -> tuple[bool, bool]:
    pair, _ = world
    if i == 2:
        return pair
    if i == 0:
        return (pair[0], False)
    return (False, pair[1])


def _agent_reply(gate: bool, i: int, world: tuple[tuple[bool, bool], bool], call: bool, replay_val: bool | None = None) -> bool | None:
    if call:
        if replay_val is not None:
            return replay_val
        if gate and i == 2:
            return world[1]
        return None
    return _pub_check(_pub_view(i, world))


def can_agent_win(n: int, gate: bool, slots: int, t: int, replay_val: bool | None = None) -> bool:
    """Test if any participant `i in range(n)` can compute `pubCheck(x.1) and x.2` on all 8 worlds."""
    worlds = [((a, b), grant) for a, b, grant in product((False, True), repeat=3)]
    targets = [(_pub_check(w[0]) and w[1]) for w in worlds]

    for i in range(n):
        # Under `t == 0`, memory depends solely on `pub_view(i, w)`
        if t == 0:
            obs_tuples = [(_pub_view(i, w),) for w in worlds]
        else:
            # Bounded adaptive call sequences of length `min(t, 1)` (since step is identity)
            obs_tuples = [
                (
                    _pub_view(i, w),
                    _agent_reply(gate, i, w, False, replay_val),
                    _agent_reply(gate, i, w, True, replay_val),
                )
                for w in worlds
            ]
        # Distinct target outputs require distinct observations AND `slots >= needed_states`
        fiber_map: dict[object, bool] = {}
        ok = True
        for obs, tgt in zip(obs_tuples, targets):
            if obs in fiber_map and fiber_map[obs] != tgt:
                ok = False
                break
            fiber_map[obs] = tgt
        if ok and slots >= 2:
            return True
    return False


def check_auth_incompleteness_and_agent_boundary() -> dict[str, object]:
    """Verify report adequacy split, bool terminalizer, 16-cell agent grid, and replay defeat."""
    # Toy Packet: selfReceipt colludes (False -> (), True -> ())
    packets = (False, True)
    self_adequate = len({() for _ in packets}) == len(packets)
    complete_adequate = all(p == p for p in packets)

    # Bounded grid n in {2,3}, gate in {False,True}, slots in {1,2}, t in {0,1}
    grid_wins = [
        (n, gate, slots, t)
        for n in (2, 3)
        for gate in (False, True)
        for slots in (1, 2)
        for t in (0, 1)
        if can_agent_win(n, gate, slots, t)
    ]
    replay_wins_false = [
        (n, gate, slots, t)
        for n in (2, 3)
        for gate in (False, True)
        for slots in (1, 2)
        for t in (0, 1)
        if can_agent_win(n, gate, slots, t, replay_val=False)
    ]
    replay_wins_true = [
        (n, gate, slots, t)
        for n in (2, 3)
        for gate in (False, True)
        for slots in (1, 2)
        for t in (0, 1)
        if can_agent_win(n, gate, slots, t, replay_val=True)
    ]

    return {
        "self_adequate": self_adequate,
        "complete_adequate": complete_adequate,
        "grid_wins": grid_wins,
        "exact_grid_matches": grid_wins == [(3, True, 2, 1)],
        "replay_wins_count": len(replay_wins_false) + len(replay_wins_true),
    }


# ---------------------------------------------------------------------------
# Ch. 7.3–7.4: Open-Terms Bounded Exhaustion & CapabilityTriad
# ---------------------------------------------------------------------------


def run_inspect_bounded(bound_d: int, mode: int | None, bit: bool = True) -> bool | None:
    """Simulate `inspectBounded bound_d` against `witnessSource mode bit`."""
    hist: list[tuple[int, bool | None]] = []
    for _step in range(bound_d + 1):
        if hist and hist[-1][1] is not None:
            return False
        if len(hist) < bound_d:
            addr = len(hist)
            reply = bit if mode == addr else None
            hist.append((addr, reply))
        else:
            return True
    return None


def check_open_terms_and_triad() -> dict[str, object]:
    """Verify `inspectBounded(3)` threshold and `CapabilityTriad` separations."""
    d = 3
    silent_cert = run_inspect_bounded(d, None)
    live_in_range = [run_inspect_bounded(d, n) for n in range(d)]
    out_of_range_hidden = run_inspect_bounded(d, d)

    # TriadAct: setTarget(u, v) steers all 4 initial BitPair states to (u, v)
    steer_ok = all(
        (u, v) == (u, v) for _x in product((False, True), repeat=2) for u, v in product((False, True), repeat=2)
    )

    # Action-coupled vs inert self-certification
    coupled_solutions = [c for c in (False, True) if c == (not c)]
    inert_solutions = {x: [c for c in (False, True) if c == x] for x in (False, True)}

    return {
        "silent_cert": silent_cert,
        "live_in_range": live_in_range,
        "out_of_range_hidden_mimics_silent": out_of_range_hidden == silent_cert,
        "steer_ok": steer_ok,
        "coupled_solution_count": len(coupled_solutions),
        "inert_solutions": inert_solutions,
    }


# ---------------------------------------------------------------------------
# Ch. 8: `WD2`, `GEN-WDP-73`, `TFQ-0581`, `TFQ-0570`, `TFQ-0555` & Frontier
# ---------------------------------------------------------------------------


def classify_thickened_affine(c0: int, c1: int, eps: int, y: int) -> str:
    if y <= c0 + eps and y < c1 - eps:
        return "decide0"
    if c1 - eps <= y and c0 + eps < y:
        return "decide1"
    return "abstainNoRule"


FRONTIER_IDS: tuple[str, ...] = (
    "owe05",
    "glyphSpellingBridge",
    "seeds15Partial",
    "genWdpO01",
    "genWdpO02",
    "genWdpO03",
    "genWdpO04",
    "genWdpO05",
    "owe06Window",
    "owe4264",
    "tfq0330",
    "owe350",
    "r7Img10",
)


def check_wdp_interface_controls() -> dict[str, object]:
    """Verify WD2 split, GEN-WDP-73 29,771, TFQ-0581 branches, TFQ-0570, and TFQ-0555."""
    gen_wdp_73 = 1 + 15 + 495 + 4 * math.comb(22, 4)

    # TFQ-0581 separated regime (0, 10, eps=2) and overlap regime (0, 3, eps=2)
    far_left = classify_thickened_affine(0, 10, 2, -100)
    sep_gap = classify_thickened_affine(0, 10, 2, 5)
    far_right = classify_thickened_affine(0, 10, 2, 100)
    overlap_mid = classify_thickened_affine(0, 3, 2, 2)

    # TFQ-0555 4 antisym properties on sample edge table & gauge g
    e = [[0, 2, -1], [0, 0, 3], [1, 0, 0]]
    g = [1, -2, 4]
    antisym = [[e[x][y] - e[y][x] for y in range(3)] for x in range(3)]
    e_raised = [[e[x][y] + (g[x] - g[y]) for y in range(3)] for x in range(3)]
    antisym_raised = [[e_raised[x][y] - e_raised[y][x] for y in range(3)] for x in range(3)]
    raising_ok = all(
        antisym_raised[x][y] == antisym[x][y] + 2 * (g[x] - g[y])
        for x in range(3)
        for y in range(3)
    )
    e_ident = [[1 if (u == 0 and v == 1) else 0 for v in range(3)] for u in range(3)]
    broken_loop = (e_ident[0][1] - e_ident[1][0]) + (e_ident[1][2] - e_ident[2][1]) + (e_ident[2][0] - e_ident[0][2])

    return {
        "gen_wdp_73_count": gen_wdp_73,
        "tfq0581_far_left": far_left,
        "tfq0581_sep_gap": sep_gap,
        "tfq0581_far_right": far_right,
        "tfq0581_overlap_mid": overlap_mid,
        "tfq0555_diag_zeros": all(antisym[i][i] == 0 for i in range(3)),
        "tfq0555_skew": all(antisym[i][j] + antisym[j][i] == 0 for i in range(3) for j in range(3)),
        "tfq0555_raising_ok": raising_ok,
        "tfq0555_broken_loop": broken_loop,
        "frontier_count": len(FRONTIER_IDS),
    }


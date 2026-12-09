"""Open-terms adaptive indistinguishability, witness protocols, and destructive complementarity.

Unifies:
- 0_jeremys_insanity/ASI/OpenTerms.lean (Witness sealed_blind vs finite address N)
- myasi/reports/new_evidence/bisim_checker.py (BFS separation vs InvariantRel audit)
- 0_jeremys_insanity/ASI/nemotron.md (destructive two-bit one-copy complementarity)
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Any, Callable, Generic, Hashable, TypeVar

from .types import require_int

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)


@dataclass(frozen=True)
class FiniteAdaptiveSystem(Generic[S, A]):
    name: str
    states: tuple[S, ...]
    actions: tuple[A, ...]
    init: Callable[[S], Any]
    avail: Callable[[S, A], bool]
    obs: Callable[[S, A], Any]
    step: Callable[[S, A], S]


def replay_experiment(
    sys: FiniteAdaptiveSystem[S, A],
    s0: S,
    t0: S,
    action_seq: tuple[A, ...],
) -> dict[str, Any]:
    """Independently replay a separating action sequence from (s0, t0)."""
    init_s, init_t = sys.init(s0), sys.init(t0)
    if init_s != init_t:
        return {
            "separates": True,
            "reason": "initial_evidence_differs",
            "step_index": 0,
            "init_s": init_s,
            "init_t": init_t,
            "trace_s": [],
            "trace_t": [],
        }

    s, t = s0, t0
    trace_s: list[tuple[Any, Any]] = []
    trace_t: list[tuple[Any, Any]] = []
    for idx, act in enumerate(action_seq):
        av_s, av_t = sys.avail(s, act), sys.avail(t, act)
        if av_s != av_t:
            return {
                "separates": True,
                "reason": "availability_mismatch",
                "step_index": idx,
                "action": act,
                "avail_s": av_s,
                "avail_t": av_t,
                "trace_s": trace_s,
                "trace_t": trace_t,
            }
        if not av_s:
            return {
                "separates": False,
                "reason": "infeasible_action_on_both",
                "step_index": idx,
                "action": act,
                "trace_s": trace_s,
                "trace_t": trace_t,
            }
        os_, ot_ = sys.obs(s, act), sys.obs(t, act)
        trace_s.append((act, os_))
        trace_t.append((act, ot_))
        if os_ != ot_:
            return {
                "separates": True,
                "reason": "observation_mismatch",
                "step_index": idx,
                "action": act,
                "obs_s": os_,
                "obs_t": ot_,
                "trace_s": trace_s,
                "trace_t": trace_t,
            }
        s, t = sys.step(s, act), sys.step(t, act)

    return {
        "separates": False,
        "reason": "all_observations_agreed",
        "trace_s": trace_s,
        "trace_t": trace_t,
    }


def audit_invariant_relation(
    sys: FiniteAdaptiveSystem[S, A],
    relation: set[tuple[S, S]],
    s0: S,
    t0: S,
) -> dict[str, Any]:
    """Audit all four InvariantRel obligations on a finite binary relation."""
    failures: list[str] = []
    if (s0, t0) not in relation:
        failures.append("initial_pair_missing")
    for s, t in sorted(relation, key=repr):
        if sys.init(s) != sys.init(t):
            failures.append(f"init_eq_failed:{s!r},{t!r}")
        for act in sys.actions:
            av_s, av_t = sys.avail(s, act), sys.avail(t, act)
            if av_s != av_t:
                failures.append(f"avail_iff_failed:{s!r},{t!r},{act!r}")
                continue
            if av_s:
                if sys.obs(s, act) != sys.obs(t, act):
                    failures.append(f"obs_eq_failed:{s!r},{t!r},{act!r}")
                ns, nt = sys.step(s, act), sys.step(t, act)
                if (ns, nt) not in relation:
                    failures.append(f"step_pres_failed:{s!r},{t!r},{act!r}")
    return {
        "valid_invariant": len(failures) == 0,
        "relation_size": len(relation),
        "failures": failures,
    }


def check_pair(sys: FiniteAdaptiveSystem[S, A], s0: S, t0: S) -> dict[str, Any]:
    """Explore paired states by BFS; return SEPARATED witness or audited INVARIANT."""
    if sys.init(s0) != sys.init(t0):
        replay = replay_experiment(sys, s0, t0, ())
        return {
            "system": sys.name,
            "pair": [repr(s0), repr(t0)],
            "status": "SEPARATED",
            "separating_actions": [],
            "replay": replay,
        }

    visited: set[tuple[S, S]] = {(s0, t0)}
    queue: deque[tuple[S, S, tuple[A, ...]]] = deque([(s0, t0, ())])

    while queue:
        s, t, path = queue.popleft()
        for act in sys.actions:
            av_s, av_t = sys.avail(s, act), sys.avail(t, act)
            if av_s != av_t:
                seq = path + (act,)
                replay = replay_experiment(sys, s0, t0, seq)
                if not replay["separates"]:
                    raise RuntimeError("Replay failed to confirm availability separation")
                return {
                    "system": sys.name,
                    "pair": [repr(s0), repr(t0)],
                    "status": "SEPARATED",
                    "separating_actions": list(seq),
                    "replay": replay,
                }
            if av_s:
                if sys.obs(s, act) != sys.obs(t, act):
                    seq = path + (act,)
                    replay = replay_experiment(sys, s0, t0, seq)
                    if not replay["separates"]:
                        raise RuntimeError("Replay failed to confirm observation separation")
                    return {
                        "system": sys.name,
                        "pair": [repr(s0), repr(t0)],
                        "status": "SEPARATED",
                        "separating_actions": list(seq),
                        "replay": replay,
                    }
                nxt = (sys.step(s, act), sys.step(t, act))
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append((nxt[0], nxt[1], path + (act,)))

    audit = audit_invariant_relation(sys, visited, s0, t0)
    if not audit["valid_invariant"]:
        raise RuntimeError(f"Invariant audit failed: {audit['failures']}")
    return {
        "system": sys.name,
        "pair": [repr(s0), repr(t0)],
        "status": "INVARIANT",
        "relation": [[repr(s), repr(t)] for s, t in sorted(visited, key=repr)],
        "audit": audit,
    }


def check_symmetry(
    sys: FiniteAdaptiveSystem[S, A],
    sigma: Callable[[S], S],
) -> dict[str, Any]:
    """Check all four SystemSymmetry obligations across finite state carrier."""
    failures: list[str] = []
    for s in sys.states:
        ss = sigma(s)
        if sys.init(ss) != sys.init(s):
            failures.append(f"init_eq:{s!r}")
        for act in sys.actions:
            av_s, av_ss = sys.avail(s, act), sys.avail(ss, act)
            if av_ss != av_s:
                failures.append(f"avail_iff:{s!r},{act!r}")
                continue
            if av_s:
                if sys.obs(ss, act) != sys.obs(s, act):
                    failures.append(f"obs_eq:{s!r},{act!r}")
                if sys.step(ss, act) != sigma(sys.step(s, act)):
                    failures.append(f"step_comm:{s!r},{act!r}")
    return {
        "system": sys.name,
        "is_symmetry": len(failures) == 0,
        "states_checked": len(sys.states),
        "failures": failures,
    }


def make_lamp_system() -> FiniteAdaptiveSystem[tuple[bool, bool], str]:
    states = tuple((w, p) for w in (False, True) for p in (False, True))
    return FiniteAdaptiveSystem(
        name="lamp_button_device",
        states=states,
        actions=("pressButton",),
        init=lambda _s: "unpressed",
        avail=lambda _s, _a: True,
        obs=lambda s, _a: s[0],
        step=lambda s, _a: s,
    )


def make_probe_system(include_coupled: bool = False) -> FiniteAdaptiveSystem[tuple[bool, bool, bool], str]:
    states = tuple(
        (b, r, m) for b in (False, True) for r in (False, True) for m in (False, True)
    )
    actions = (
        ("buildMeter", "readR", "flipR", "coupleMeter")
        if include_coupled
        else ("buildMeter", "readR", "flipR")
    )

    def avail(s: tuple[bool, bool, bool], a: str) -> bool:
        return True if a in ("buildMeter", "flipR") else s[2]

    def obs(s: tuple[bool, bool, bool], a: str) -> Any:
        b, r, _m = s
        if a in ("buildMeter", "flipR"):
            return None
        if a == "readR":
            return r
        if a == "coupleMeter":
            return b ^ r
        raise ValueError(f"Unknown action: {a}")

    def step(s: tuple[bool, bool, bool], a: str) -> tuple[bool, bool, bool]:
        b, r, m = s
        if a == "buildMeter":
            return (b, r, True)
        if a == "flipR":
            return (b, not r, m)
        return s

    return FiniteAdaptiveSystem(
        name="probe_system_coupled" if include_coupled else "probe_system_base",
        states=states,
        actions=actions,
        init=lambda _s: "const_init",
        avail=avail,
        obs=obs,
        step=step,
    )


def make_open_terms_witness_system(max_addr: int = 3) -> FiniteAdaptiveSystem[tuple[int | None, bool, int], int]:
    """Finite-window mirror of OpenTerms.Witness:
    state = (mode: None | 0..max_addr-1, hidden_bit: bool, probes_made: 0..max_addr).
    """
    require_int(max_addr, "max_addr")
    modes: tuple[int | None, ...] = (None,) + tuple(range(max_addr))
    states = tuple(
        (m, b, j)
        for m in modes
        for b in (False, True)
        for j in range(max_addr + 1)
    )
    actions = tuple(range(max_addr))

    def avail(s: tuple[int | None, bool, int], a: int) -> bool:
        _m, _b, j = s
        return a <= j and j < max_addr

    def obs(s: tuple[int | None, bool, int], a: int) -> bool | None:
        m, b, _j = s
        return b if m == a else None

    def step(s: tuple[int | None, bool, int], _a: int) -> tuple[int | None, bool, int]:
        m, b, j = s
        return (m, b, min(max_addr, j + 1))

    return FiniteAdaptiveSystem(
        name=f"open_terms_witness_w{max_addr}",
        states=states,
        actions=actions,
        init=lambda _s: (),
        avail=avail,
        obs=obs,
        step=step,
    )


def make_destructive_two_bit_system() -> FiniteAdaptiveSystem[tuple[bool, bool], str]:
    """Nemotron one-copy destructive complementarity substrate:
    measuring m1 reads bit0 and resets bit1 to False; measuring m2 reads bit1 and resets bit0 to False.
    """
    states = tuple((b0, b1) for b0 in (False, True) for b1 in (False, True))

    def obs(s: tuple[bool, bool], a: str) -> bool:
        return s[0] if a == "m1" else s[1]

    def step(s: tuple[bool, bool], a: str) -> tuple[bool, bool]:
        if a == "m1":
            return (s[0], False)
        return (False, s[1])

    return FiniteAdaptiveSystem(
        name="destructive_two_bit_one_copy",
        states=states,
        actions=("m1", "m2"),
        init=lambda _s: "sealed_copy",
        avail=lambda _s, _a: True,
        obs=obs,
        step=step,
    )

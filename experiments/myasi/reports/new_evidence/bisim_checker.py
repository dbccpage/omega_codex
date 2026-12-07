"""Independent finite deterministic checker for adaptive indistinguishability.

This script is an independent finite verification route (separate from the general
Lean 4 theorem in NewEvidence.lean). Given a finite deterministic transition system
and a starting pair `(s0, t0)`, it explores paired configurations via BFS and returns
either:

1. `SEPARATED`: a finite separating experiment (action sequence + replayable
   observations or action-availability mismatch); or
2. `INVARIANT`: a finite relation `R` containing `(s0, t0)`, independently audited
   against all four `InvariantRel` obligations (`init_eq`, `avail_iff`, `obs_eq`,
   `step_pres`).

It also provides a separate `check_symmetry` verifier for the symmetry proof route.
Zero floating-point arithmetic is used anywhere.
"""

from __future__ import annotations

import json
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Generic, Hashable, TypeVar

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
    """Independently replay a candidate separating experiment from `(s0, t0)`."""
    init_s = sys.init(s0)
    init_t = sys.init(t0)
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
        av_s = sys.avail(s, act)
        av_t = sys.avail(t, act)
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
                "reason": "inadmissible_action_on_both",
                "step_index": idx,
                "action": act,
                "trace_s": trace_s,
                "trace_t": trace_t,
            }
        os_ = sys.obs(s, act)
        ot_ = sys.obs(t, act)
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
        s = sys.step(s, act)
        t = sys.step(t, act)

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
    """Independently check all four `InvariantRel` obligations on a finite relation."""
    failures: list[str] = []
    if (s0, t0) not in relation:
        failures.append("initial_pair_missing")
    for s, t in sorted(relation, key=repr):
        if sys.init(s) != sys.init(t):
            failures.append(f"init_eq_failed:{s!r},{t!r}")
        for act in sys.actions:
            av_s = sys.avail(s, act)
            av_t = sys.avail(t, act)
            if av_s != av_t:
                failures.append(f"avail_iff_failed:{s!r},{t!r},{act!r}")
                continue
            if av_s:
                if sys.obs(s, act) != sys.obs(t, act):
                    failures.append(f"obs_eq_failed:{s!r},{t!r},{act!r}")
                ns, nt = sys.step(s, act), sys.step(t, act)
                if (ns, nt) not in relation:
                    failures.append(f"step_pres_failed:{s!r},{t!r},{act!r}->({ns!r},{nt!r})")
    return {
        "valid_invariant": len(failures) == 0,
        "relation_size": len(relation),
        "failures": failures,
    }


def check_pair(
    sys: FiniteAdaptiveSystem[S, A], s0: S, t0: S
) -> dict[str, Any]:
    """Explore paired configurations from `(s0, t0)`.

    Returns either a verified separating experiment (`status == "SEPARATED"`)
    or a verified closed invariant relation (`status == "INVARIANT"`).
    """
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
            av_s = sys.avail(s, act)
            av_t = sys.avail(t, act)
            if av_s != av_t:
                seq = path + (act,)
                replay = replay_experiment(sys, s0, t0, seq)
                if not replay["separates"]:
                    raise RuntimeError("Internal error: replay failed to confirm separation")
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
                        raise RuntimeError("Internal error: replay failed to confirm separation")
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
        raise RuntimeError(f"Internal error: invariant audit failed: {audit['failures']}")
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
    """Independently check all four `SystemSymmetry` obligations over all finite states."""
    failures: list[str] = []
    for s in sys.states:
        ss = sigma(s)
        if sys.init(ss) != sys.init(s):
            failures.append(f"init_eq:{s!r}")
        for act in sys.actions:
            av_s = sys.avail(s, act)
            av_ss = sys.avail(ss, act)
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
        if a in ("buildMeter", "flipR"):
            return True
        return s[2]

    def obs(s: tuple[bool, bool, bool], a: str) -> Any:
        b, r, _m = s
        if a == "buildMeter":
            return None
        if a == "readR":
            return r
        if a == "flipR":
            return None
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


def run_all_cross_checks() -> dict[str, Any]:
    lamp = make_lamp_system()
    probe_base = make_probe_system(include_coupled=False)
    probe_coupled = make_probe_system(include_coupled=True)
    flip_b = lambda s: (not s[0], s[1], s[2])

    return {
        "note": (
            "Independent finite deterministic verification route (distinct from the "
            "general Lean 4 theorems in NewEvidence.lean)."
        ),
        "lamp_wired_vs_unwired": check_pair(lamp, (True, False), (False, False)),
        "lamp_irrelevant_paint_pair": check_pair(lamp, (True, False), (True, True)),
        "probe_base_different_r": check_pair(probe_base, (False, False, False), (False, True, False)),
        "probe_base_different_b": check_pair(probe_base, (False, False, False), (True, False, False)),
        "probe_coupled_different_b": check_pair(probe_coupled, (False, False, False), (True, False, False)),
        "symmetry_flipB_on_base": check_symmetry(probe_base, flip_b),
        "symmetry_flipB_on_coupled": check_symmetry(probe_coupled, flip_b),
    }


def main() -> None:
    report = run_all_cross_checks()
    out_path = Path(__file__).resolve().parent / "bisim_checker_results.json"
    text = json.dumps(report, indent=2)
    out_path.write_text(text + "\n", encoding="utf-8", newline="\n")
    print(text)


if __name__ == "__main__":
    main()

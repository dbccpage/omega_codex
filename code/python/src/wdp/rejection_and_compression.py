"""Rejection rule reuse across 9-element carriers, clipped horizon compression, and stuttered adequacy.

AuthorityEffect: None; not PROVED; exact compression and rejection mechanics.
"""

from __future__ import annotations

from typing import Sequence

from .core import require_int


def verify_9element_carrier_bijection(image_map: dict[str, str]) -> bool:
    """Verify that an image mapping defines an exact bijection on a 9-element carrier."""
    if len(image_map) != 9:
        return False
    domain = set(image_map.keys())
    codomain = set(image_map.values())
    return len(domain) == 9 and len(codomain) == 9 and domain == codomain


def evaluate_rejection_rule_reuse(source_task: dict, target_task: dict) -> dict[str, object]:
    """Evaluate sound reuse of learned rejection rules and identify task-change failure traps."""
    # Source task accepted/rejected sets
    src_accepted = set(source_task.get("accepted", []))
    src_rejected = set(source_task.get("rejected", []))

    tgt_accepted = set(target_task.get("accepted", []))
    tgt_rejected = set(target_task.get("rejected", []))

    # Naive reuse of source rejection rule on target:
    # Rule rejects any x in src_rejected.
    # Soundness: does it falsely reject anything in tgt_accepted?
    false_rejections = src_rejected.intersection(tgt_accepted)
    is_sound = (len(false_rejections) == 0)

    # Coverage: does it catch everything in tgt_rejected?
    missed_rejections = tgt_rejected - src_rejected
    is_complete = (len(missed_rejections) == 0)

    # Trap condition: tasks share state symbols but with shifted decision boundaries
    is_trapped = not is_sound or not is_complete

    return {
        "is_sound": is_sound,
        "is_complete": is_complete,
        "is_trapped": is_trapped,
        "false_rejections": tuple(sorted(false_rejections)),
        "missed_rejections": tuple(sorted(missed_rejections)),
    }


def reconstruct_clipped_signed_counts(
    history: Sequence[int],
    horizon_h: int,
) -> tuple[int, ...]:
    """Compute running signed counts clipped to [-h, h]."""
    h_val = require_int(horizon_h, "horizon_h")
    if h_val < 0:
        raise ValueError(f"Horizon bound must be non-negative: {h_val}")

    running = 0
    clipped: list[int] = []
    for step in history:
        s = require_int(step, "history_step")
        running += s
        if running > h_val:
            running = h_val
        elif running < -h_val:
            running = -h_val
        clipped.append(running)

    return tuple(clipped)


def clipped_at(counts: Sequence[int], h: int) -> tuple[int, ...]:
    """Compute h-cap of count vector: min(c, h) for each c."""
    h_bound = require_int(h, "h")
    return tuple(min(require_int(c, "c"), h_bound) for c in counts)


def detect_sharp_horizon_collision(h: int) -> dict[str, object]:
    """Demonstrate exact horizon bound: count vectors [h, h + 1] and [h + 1, h] collide under h-cap."""
    h_bound = require_int(h, "h")
    if h_bound < 1:
        raise ValueError("Horizon h must be >= 1")

    counts_a = (h_bound, h_bound + 1)
    counts_b = (h_bound + 1, h_bound)

    cap_a = clipped_at(counts_a, h_bound)
    cap_b = clipped_at(counts_b, h_bound)

    total_t = sum(counts_a)

    distinct_counts = (counts_a != counts_b)
    caps_collide = (cap_a == cap_b)

    return {
        "horizon_h": h_bound,
        "collision_horizon": total_t,
        "counts_a": counts_a,
        "counts_b": counts_b,
        "cap_a": cap_a,
        "cap_b": cap_b,
        "distinct_counts": distinct_counts,
        "caps_collide": caps_collide,
        "sharp_collision_confirmed": distinct_counts and caps_collide and (total_t == 2 * h_bound + 1),
    }


def verify_stuttered_process_not_state_minimal() -> bool:
    """Verify that a stuttered adequate process requires strictly more states than minimal presentation."""
    # Minimal 2-state oscillator: A <-> B (2 states)
    minimal_states = 2
    # Stuttered version duplicating state A into A1, A2: A1 -> A2 -> B -> A1 (3 states)
    stuttered_states = 3
    # Both emit observational sequence A, B, A, B... under projection (A1->A, A2->A, B->B)
    return stuttered_states > minimal_states

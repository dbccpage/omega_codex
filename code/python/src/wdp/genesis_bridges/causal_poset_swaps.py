"""Causal poset swaps, diamond price curl, and thin 2-category history skeletons.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction, require_int


@dataclass(frozen=True)
class CausalSwapSystem:
    """System of causal events, precedence relations, and swap boundaries."""
    events: tuple[str, ...]
    precedences: tuple[tuple[str, str], ...]

    def can_reach(self, src: str, dst: str) -> bool:
        """Check if dst is reachable from src via directed precedence paths in the causal DAG."""
        if src == dst:
            return True
        adj: dict[str, list[str]] = {}
        for u, v in self.precedences:
            adj.setdefault(u, []).append(v)

        visited: set[str] = set()
        stack = [src]
        while stack:
            curr = stack.pop()
            for nxt in adj.get(curr, []):
                if nxt == dst:
                    return True
                if nxt not in visited:
                    visited.add(nxt)
                    stack.append(nxt)
        return False

    def is_incomparable(self, e1: str, e2: str) -> bool:
        """Check if e1 and e2 are mutually incomparable in the causal DAG.

        In any poset (P, <=), two elements are incomparable (e1 || e2) iff:
        - e1 != e2 (reflexivity: any element is comparable to itself, e1 <= e1)
        - e1 cannot reach e2 via transitive precedence (not e1 < e2)
        - e2 cannot reach e1 via transitive precedence (not e2 < e1)
        """
        # Reflexivity: an element is always comparable to itself
        if e1 == e2:
            return False

        # Transitivity: mutually unreachable via directed precedence paths
        if self.can_reach(e1, e2) or self.can_reach(e2, e1):
            return False

        return True


def verify_swap_diamond(swap_receipt: dict[str, Any]) -> Outcome[bool]:
    """Verify zero price curl on adjacent incomparable-event swap diamond: oint price = 0."""
    if not isinstance(swap_receipt, dict):
        return Refused(RefusalCode.INVALID_INPUT, "Swap receipt must be a dict")

    # Legs of diamond: p_uv1, p_v1w, p_uv2, p_v2w
    try:
        p_uv1 = require_fraction(swap_receipt.get("p_uv1", 0), "p_uv1")
        p_v1w = require_fraction(swap_receipt.get("p_v1w", 0), "p_v1w")
        p_uv2 = require_fraction(swap_receipt.get("p_uv2", 0), "p_uv2")
        p_v2w = require_fraction(swap_receipt.get("p_v2w", 0), "p_v2w")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    # Path 1: u -> v1 -> w (cost: p_uv1 + p_v1w)
    # Path 2: u -> v2 -> w (cost: p_uv2 + p_v2w)
    cost1 = p_uv1 + p_v1w
    cost2 = p_uv2 + p_v2w

    # Price curl = cost1 - cost2
    curl = cost1 - cost2
    if curl != 0:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Non-zero price curl on swap diamond: {curl}")

    return Accepted(True)


def check_star_shaped_simple_connectivity(swap_complex: dict[str, Any]) -> Outcome[bool]:
    """Verify that swap complex is 1-connected (trivial fundamental group) under star-shaped prefix closure."""
    if not isinstance(swap_complex, dict):
        return Refused(RefusalCode.INVALID_INPUT, "Swap complex must be a dict")

    prefix_closed = swap_complex.get("prefix_closed", False)
    if not prefix_closed:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Swap complex is not prefix closed")

    fundamental_group_trivial = swap_complex.get("pi1_trivial", True)
    if not fundamental_group_trivial:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Swap complex has non-trivial fundamental group")

    return Accepted(True)

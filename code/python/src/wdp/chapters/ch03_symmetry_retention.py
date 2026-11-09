"""Canonical Chapter 3: Symmetry, Nonselection, and the Price of Retention.

AuthorityEffect: None; constructive group actions and partition refinement.
Governing claim: WDP-CH03-P01 (No equivariant selection) & P02 (Bisimulation congruence).
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from itertools import permutations
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_int


@dataclass(frozen=True)
class PermutationAction:
    """A finite group action specified by permutation generators on a carrier."""
    carrier: tuple[int, ...]
    generators: tuple[tuple[int, ...], ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "carrier", tuple(require_int(x, "carrier") for x in self.carrier))
        for g in self.generators:
            if len(g) != len(self.carrier):
                raise ValueError("Generator permutation length mismatch with carrier")


def find_fixed_points(action: PermutationAction) -> tuple[int, ...]:
    """Compute X^G = {x in X : forall g in G, g(x) = x}."""
    fixed: list[int] = []
    for i, x in enumerate(action.carrier):
        if all(g[i] == i for g in action.generators):
            fixed.append(x)
    return tuple(fixed)


def verify_no_equivariant_selection(n: int) -> bool:
    """Verify that Sym(n) on Fin(n) has no fixed points for n >= 2."""
    require_int(n, "n")
    if n < 2:
        return False
    carrier = tuple(range(n))
    # Full symmetric group generators: transpositions (0 1) and cyclic shift (0 1 ... n-1)
    g_swap = list(range(n))
    g_swap[0], g_swap[1] = g_swap[1], g_swap[0]
    g_cycle = [(i + 1) % n for i in range(n)]
    action = PermutationAction(carrier=carrier, generators=(tuple(g_swap), tuple(g_cycle)))
    fixed = find_fixed_points(action)
    return len(fixed) == 0


def partition_refinement_congruence(
    states: tuple[int, ...],
    transitions: dict[str, dict[int, int]],
    readouts: dict[int, str],
) -> tuple[frozenset[int], ...]:
    """Compute the coarsest update-congruent bisimulation partition."""
    for s in states:
        require_int(s, "state")

    # Initial partition: split by readout output
    by_readout: dict[str, set[int]] = defaultdict(set)
    for s in states:
        by_readout[readouts[s]].add(s)

    partition = [frozenset(block) for block in by_readout.values()]
    changed = True

    while changed:
        changed = False
        new_partition: list[frozenset[int]] = []
        for block in partition:
            if len(block) <= 1:
                new_partition.append(block)
                continue

            # Signature for each state in block under transitions
            sub_split: dict[tuple[tuple[str, int], ...], set[int]] = defaultdict(set)
            for s in block:
                sig_list: list[tuple[str, int]] = []
                for symbol in sorted(transitions.keys()):
                    target = transitions[symbol][s]
                    # Find which block target belongs to
                    target_block_idx = next(i for i, b in enumerate(partition) if target in b)
                    sig_list.append((symbol, target_block_idx))
                sub_split[tuple(sig_list)].add(s)

            if len(sub_split) > 1:
                changed = True
                for sub_block in sub_split.values():
                    new_partition.append(frozenset(sub_block))
            else:
                new_partition.append(block)

        partition = new_partition

    # Sort partition deterministically
    return tuple(sorted(partition, key=lambda b: sorted(b)))


def evaluate_ch03() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 3 nonselection and retention invariants."""
    # Sym(1) has 1 fixed point (trivial), but Sym(2) and Sym(3) have 0 fixed points
    no_sel_2 = verify_no_equivariant_selection(2)
    no_sel_3 = verify_no_equivariant_selection(3)
    if not (no_sel_2 and no_sel_3):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Equivariant nonselection verification failed on Sym(2) or Sym(3)",
        )

    # 4-state automaton bisimulation test: states 1 and 2 are bisimilar clones
    states = (0, 1, 2, 3)
    transitions = {
        "step": {0: 1, 1: 3, 2: 3, 3: 3}
    }
    readouts = {0: "init", 1: "mid", 2: "mid", 3: "halt"}
    congruence = partition_refinement_congruence(states, transitions, readouts)

    # Expect 3 blocks: {0}, {1, 2}, {3}
    expected_blocks = (frozenset({0}), frozenset({1, 2}), frozenset({3}))
    if congruence != expected_blocks:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Bisimulation partition mismatch: expected {expected_blocks}, got {congruence}",
        )

    return Accepted({
        "chapter": 3,
        "no_equivariant_selection_sym2": no_sel_2,
        "no_equivariant_selection_sym3": no_sel_3,
        "bisimulation_partition_blocks": len(congruence),
        "bisimilar_clones_merged": frozenset({1, 2}) in congruence,
        "authority_effect": AuthorityEffect.NONE,
    })

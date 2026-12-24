"""PO-OE-CORE-001: Projection-Context Congruence & Partition Refinement.

Implements the exact finite partition refinement algorithm, returning projection witnesses,
Core_C(ker o) computation, and replay receipts under AuthorityEffect: None.

Carrier discipline
------------------
The engine is indexed by an exhibited finite carrier: a state list ``X``, a finite
generator family ``C`` acting on ``X``, and an observation ``o`` on ``X``. Both
preconditions are checked at construction, not assumed:

- every generator maps ``X`` into ``X`` (no successor outside the declared carrier);
- ``state_id_fn`` is injective on ``X`` (no state silently absorbed by another).

Nothing here quantifies over states outside ``X`` or contexts outside ``C``.
"""

from __future__ import annotations

import hashlib
import json
from collections import deque
from dataclasses import dataclass
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Tuple

State = Any
ContextSymbol = str
StateId = str


@dataclass(frozen=True)
class ReturningProjectionWitness:
    """Certifies that ``ker o`` identifies x and y, but a context word separates them.

    The word is *returning*: ``o(x) == o(y)`` holds, yet applying ``context_word``
    drives the pair to states with differing observations. A pair already split by
    ``o`` alone needs no context and is not represented by this class, so
    ``context_word`` is always non-empty.

    Construction refuses any instance whose own recorded observations fail to
    exhibit a difference — a witness that does not witness is a contradiction,
    not a record.
    """

    state_x: StateId
    state_y: StateId
    context_word: Tuple[ContextSymbol, ...]
    obs_x_after: str
    obs_y_after: str

    def __post_init__(self) -> None:
        if self.state_x == self.state_y:
            raise ValueError(
                f"witness must separate two distinct states; got {self.state_x!r} twice"
            )
        if not self.context_word:
            raise ValueError(
                f"returning witness for {self.state_x!r}/{self.state_y!r} needs a "
                "non-empty context word; an empty word means ker o already separates them"
            )
        if self.obs_x_after == self.obs_y_after:
            raise ValueError(
                f"witness for {self.state_x!r}/{self.state_y!r} under word "
                f"{self.context_word} records identical observations "
                f"{self.obs_x_after!r}; it exhibits no difference"
            )

    def to_dict(self) -> Dict[str, Any]:
        return {
            "state_x": self.state_x,
            "state_y": self.state_y,
            "context_word": list(self.context_word),
            "obs_x_after": self.obs_x_after,
            "obs_y_after": self.obs_y_after,
        }


@dataclass
class PartitionRefinementResult:
    """Output of Core_C(ker o) finite partition refinement.

    ``initial_blocks`` and ``final_blocks`` are canonically ordered (members
    sorted, blocks sorted by first member) so the receipt is stable across
    permutations of the input state list.
    """

    initial_blocks: List[List[StateId]]
    final_blocks: List[List[StateId]]
    splits_count: int
    witnesses: List[ReturningProjectionWitness]
    is_invariant: bool
    receipt_hash: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "initial_blocks_count": len(self.initial_blocks),
            "final_blocks_count": len(self.final_blocks),
            "splits_count": self.splits_count,
            "witnesses": [w.to_dict() for w in self.witnesses],
            "is_invariant": self.is_invariant,
            "receipt_hash": self.receipt_hash,
            "authority_effect": "None",
        }


def _canonical(blocks: List[List[StateId]]) -> List[List[StateId]]:
    return sorted((sorted(block) for block in blocks), key=lambda b: b[0])


class ProjectionContextCongruenceEngine:
    """Exact partition refinement engine for a monoid action on a finite state space X."""

    def __init__(
        self,
        states: List[State],
        generators: Dict[ContextSymbol, Callable[[State], State]],
        observation_fn: Callable[[State], Any],
        state_id_fn: Optional[Callable[[State], str]] = None,
    ):
        self.states = list(states)
        self.generators = generators
        self.observation_fn = observation_fn
        self.state_id_fn = state_id_fn or (lambda s: str(s))

        self.state_map: Dict[StateId, State] = {}
        for state in self.states:
            sid = self.state_id_fn(state)
            if sid in self.state_map:
                raise ValueError(
                    f"state_id collision on {sid!r}: two distinct states share an id, "
                    "so one would be silently dropped from the partition"
                )
            self.state_map[sid] = state

        self.state_ids: List[StateId] = sorted(self.state_map)

        # Successor table, built once. Doubles as the closure check: a generator
        # leaving X would otherwise be absorbed into a sentinel block.
        self.successors: Dict[Tuple[ContextSymbol, StateId], StateId] = {}
        for gen_name in sorted(self.generators):
            gen_fn = self.generators[gen_name]
            for sid in self.state_ids:
                succ_id = self.state_id_fn(gen_fn(self.state_map[sid]))
                if succ_id not in self.state_map:
                    raise ValueError(
                        f"generator {gen_name!r} maps {sid!r} to {succ_id!r}, which is "
                        "outside the declared state space X; the carrier is not closed "
                        "under the context family"
                    )
                self.successors[(gen_name, sid)] = succ_id

    def _observation_of(self, sid: StateId) -> Any:
        return self.observation_fn(self.state_map[sid])

    def _initial_partition(self) -> List[List[StateId]]:
        obs_to_block: Dict[str, List[StateId]] = {}
        for sid in self.state_ids:
            obs_to_block.setdefault(repr(self._observation_of(sid)), []).append(sid)
        return list(obs_to_block.values())

    def _separating_words(self) -> Dict[FrozenSet[StateId], Tuple[ContextSymbol, ...]]:
        """Shortest separating word for every separable pair, by backward BFS.

        Level 0 is the set of pairs already split by ``o``. A pair ``{x, y}`` sits
        at level k+1 when some generator ``g`` drives it onto a level-k pair; its
        word is then ``(g,) + word(g(x), g(y))``. BFS order yields shortest words,
        and exhausting the queue yields *every* separable pair — the two properties
        a truncated per-round lookup cannot provide.
        """
        preimage: Dict[Tuple[ContextSymbol, StateId], List[StateId]] = {}
        for (gen_name, sid), succ_id in self.successors.items():
            preimage.setdefault((gen_name, succ_id), []).append(sid)

        words: Dict[FrozenSet[StateId], Tuple[ContextSymbol, ...]] = {}
        queue: deque = deque()

        for i, x in enumerate(self.state_ids):
            for y in self.state_ids[i + 1 :]:
                if self._observation_of(x) != self._observation_of(y):
                    words[frozenset((x, y))] = ()
                    queue.append((x, y))

        while queue:
            u, v = queue.popleft()
            suffix = words[frozenset((u, v))]
            for gen_name in sorted(self.generators):
                for x in preimage.get((gen_name, u), ()):
                    for y in preimage.get((gen_name, v), ()):
                        if x == y:
                            continue
                        key = frozenset((x, y))
                        if key in words:
                            continue
                        words[key] = (gen_name,) + suffix
                        queue.append((x, y))

        return words

    def _apply_word(self, sid: StateId, word: Tuple[ContextSymbol, ...]) -> StateId:
        for symbol in word:
            sid = self.successors[(symbol, sid)]
        return sid

    def compute_core_c(self) -> PartitionRefinementResult:
        """Run exact partition refinement to compute X / Core_C(ker o)."""
        blocks = self._initial_partition()
        initial_blocks = _canonical(blocks)
        splits_count = 0
        changed = True

        while changed:
            changed = False
            state_to_block: Dict[StateId, int] = {
                sid: b_idx for b_idx, block in enumerate(blocks) for sid in block
            }
            new_blocks: List[List[StateId]] = []

            for block in blocks:
                if len(block) <= 1:
                    new_blocks.append(block)
                    continue

                signature_map: Dict[
                    Tuple[Tuple[ContextSymbol, int], ...], List[StateId]
                ] = {}
                for sid in block:
                    signature = tuple(
                        (gen_name, state_to_block[self.successors[(gen_name, sid)]])
                        for gen_name in sorted(self.generators)
                    )
                    signature_map.setdefault(signature, []).append(sid)

                sub_blocks = list(signature_map.values())
                if len(sub_blocks) > 1:
                    changed = True
                    splits_count += 1
                new_blocks.extend(sub_blocks)

            blocks = new_blocks

        final_blocks = _canonical(blocks)

        # Witnesses are derived from the finished partition, not sampled mid-round,
        # so the emitted set is exactly the returning pairs and every word is real.
        initial_of = {sid: i for i, b in enumerate(initial_blocks) for sid in b}
        final_of = {sid: i for i, b in enumerate(final_blocks) for sid in b}
        words = self._separating_words()

        witnesses: List[ReturningProjectionWitness] = []
        for pair, word in sorted(words.items(), key=lambda kv: sorted(kv[0])):
            x, y = sorted(pair)
            if not word:
                continue  # separated by o alone; not a returning witness
            if initial_of[x] != initial_of[y] or final_of[x] == final_of[y]:
                continue
            witnesses.append(
                ReturningProjectionWitness(
                    state_x=x,
                    state_y=y,
                    context_word=word,
                    obs_x_after=str(self._observation_of(self._apply_word(x, word))),
                    obs_y_after=str(self._observation_of(self._apply_word(y, word))),
                )
            )

        receipt_hash = hashlib.sha256(
            json.dumps(
                {
                    "generators": sorted(self.generators),
                    "initial_blocks": initial_blocks,
                    "final_blocks": final_blocks,
                    "splits_count": splits_count,
                },
                sort_keys=True,
                separators=(",", ":"),
            ).encode("utf-8")
        ).hexdigest()

        return PartitionRefinementResult(
            initial_blocks=initial_blocks,
            final_blocks=final_blocks,
            splits_count=splits_count,
            witnesses=witnesses,
            is_invariant=(splits_count == 0),
            receipt_hash=receipt_hash,
        )

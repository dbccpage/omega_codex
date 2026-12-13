"""Minimal finite quotient + independent checker (MUSE-IR-004 checkpoint 4).

Self-contained. No import from cp2/cp3 (cp2 was an empty fixtures/ dir and
cp3 was absent at start; see REPORT.md).

Terms
-----
carrier    : finite set of states S
alphabet   : finite set of letters A
transition : total deterministic delta : S x A -> S
readout    : rho : S -> observable values (compared by equality only)
probe P    : marked subset of S, encoded as a boolean per state.
             "P known" means the partition is required to respect the
             actual values of P, not a fresh/unbound literal.
partition  : set partition of S (the candidate quotient's blocks)
marked partition : a partition respecting readout and probe on every block
stable     : for every block B and letter a, delta(B, a) lies in one block
sound quotient : deterministic quotient transition exists and readout+probe
             are well defined on blocks, hence preserved under every word
             (induction on word length; the finite checks here verify the
             one-step hypotheses of that induction, not the induction itself)
distinguishing word for (s, t): a word w with
             (rho, P)(delta(s, w)) != (rho, P)(delta(t, w)).
             The empty word is allowed (immediate readout/probe difference).

The checker (check_partition) does NOT call the solver
(coarsest_partition). Coarsestness is checked independently: every pair in
different blocks must have a distinguishing word, found by BFS on the pair
graph. BFS on pairs also proves minimality of the word length and, when it
exhausts the reachable pair graph with no readout/probe difference, proves
that no distinguishing word exists (witness: none).

Exactness: all checks are equality on finite data. No floats anywhere in
this file. Timing/memory floats live only in attacks.py metrics.
"""
from collections import deque
import hashlib
import json


class System:
    """A finite deterministic transition system with readout and probe."""

    def __init__(self, states, alphabet, delta, readout, probe):
        self.states = tuple(states)
        self.alphabet = tuple(alphabet)
        self.delta = dict(delta)      # (state, letter) -> state
        self.readout = dict(readout)  # state -> hashable observable
        self.probe = dict(probe)      # state -> bool (membership in P)
        self.validate()

    def validate(self):
        assert len(set(self.states)) == len(self.states), "duplicate states"
        assert len(set(self.alphabet)) == len(self.alphabet), "duplicate letters"
        sset = set(self.states)
        for s in self.states:
            assert s in self.readout, f"readout missing for {s!r}"
            assert s in self.probe, f"probe missing for {s!r}"
            assert isinstance(self.probe[s], bool), f"probe not bool for {s!r}"
            for a in self.alphabet:
                assert (s, a) in self.delta, f"transition missing {(s, a)!r}"
                assert self.delta[(s, a)] in sset, f"transition leaves carrier {(s, a)!r}"
        assert set(self.delta) == {(s, a) for s in self.states for a in self.alphabet}

    def step(self, s, word):
        for a in word:
            s = self.delta[(s, a)]
        return s

    def observable(self, s):
        return (self.readout[s], self.probe[s])

    def spec(self):
        """Canonical JSON-able spec (deterministic ordering)."""
        return {
            "states": [str(s) for s in self.states],
            "alphabet": [str(a) for a in self.alphabet],
            "delta": {f"{s}|{a}": str(self.delta[(s, a)])
                      for s in self.states for a in self.alphabet},
            "readout": {str(s): repr(self.readout[s]) for s in self.states},
            "probe": {str(s): self.probe[s] for s in self.states},
        }

    def digest(self):
        blob = json.dumps(self.spec(), sort_keys=True, separators=(",", ":")).encode()
        return hashlib.sha256(blob).hexdigest()


def distinguishing_word(system, s, t):
    """Shortest distinguishing word for (s, t) by BFS on the pair graph.

    Returns a tuple of letters, or None if the reachable pair graph is
    exhausted with observables agreeing everywhere (proof that no
    distinguishing word exists, by closure of the reachable pairs).
    BFS layering proves minimality of the returned length.
    """
    start = (s, t)
    seen = {start}
    queue = deque([(s, t, ())])
    while queue:
        x, y, w = queue.popleft()
        if system.observable(x) != system.observable(y):
            return w
        for a in system.alphabet:
            pair = (system.delta[(x, a)], system.delta[(y, a)])
            if pair not in seen:
                seen.add(pair)
                queue.append((pair[0], pair[1], w + (a,)))
    return None


def reachable_pairs(system, s, t):
    """All pairs reachable from (s, t); used as the 'witness: none' closure."""
    seen = {(s, t)}
    queue = deque([(s, t)])
    while queue:
        x, y = queue.popleft()
        for a in system.alphabet:
            pair = (system.delta[(x, a)], system.delta[(y, a)])
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    return seen


def coarsest_partition(system):
    """Solver: coarsest stable marked partition, by iterative refinement.

    Deterministic block ordering (sorted by repr of members).
    The checker below never calls this.
    """
    blocks = {}
    for s in system.states:
        blocks.setdefault(system.observable(s), []).append(s)
    partition = [tuple(sorted(v, key=repr)) for v in blocks.values()]
    while True:
        block_of = {s: i for i, b in enumerate(partition) for s in b}
        refined = []
        changed = False
        for b in partition:
            groups = {}
            for s in b:
                sig = tuple(block_of[system.delta[(s, a)]] for a in system.alphabet)
                groups.setdefault(sig, []).append(s)
            if len(groups) > 1:
                changed = True
            refined.extend(tuple(sorted(v, key=repr)) for v in groups.values())
        partition = sorted(refined, key=lambda b: [repr(x) for x in b])
        if not changed:
            return tuple(partition)


def check_partition(system, partition, claim_coarsest=True):
    """Independent checker. Returns (ok, reasons).

    Checks, in order: exact cover, nonempty blocks, readout+probe constant
    on blocks (marked), stability. If claim_coarsest, additionally every
    cross-block pair must carry a distinguishing word; a cross-block pair
    with none is an over-refinement and the coarsest claim is rejected
    (the partition may still be sound -- soundness and coarsestness are
    separate claims and are reported separately by the caller).
    """
    reasons = []
    flat = [s for b in partition for s in b]
    if sorted(map(repr, flat)) != sorted(map(repr, system.states)):
        reasons.append("not an exact cover of the carrier")
        return False, reasons
    if any(len(b) == 0 for b in partition):
        reasons.append("empty block")
    block_of = {s: i for i, b in enumerate(partition) for s in b}
    for b in partition:
        obs = {system.observable(s) for s in b}
        if len(obs) > 1:
            reasons.append(f"block {b!r} mixes readout/probe values {sorted(map(repr, obs))}")
        for a in system.alphabet:
            targets = {block_of[system.delta[(s, a)]] for s in b}
            if len(targets) > 1:
                reasons.append(f"block {b!r} unstable under letter {a!r}")
    if reasons:
        return False, reasons
    if claim_coarsest:
        for i, b1 in enumerate(partition):
            for b2 in partition[i + 1:]:
                for s in b1:
                    for t in b2:
                        if distinguishing_word(system, s, t) is None:
                            reasons.append(
                                f"over-refined: no distinguishing witness for "
                                f"cross-block pair ({s!r}, {t!r})")
                            return False, reasons
    return True, reasons


def canonical_partition(partition):
    return sorted([sorted(str(s) for s in b) for b in partition])

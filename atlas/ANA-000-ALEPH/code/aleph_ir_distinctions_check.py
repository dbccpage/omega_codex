#!/usr/bin/env python3
"""Exact finite check of the MUSE-IR-004 distinctions characterization.

Consolidated into ANA-000-ONE-ALEPH from omega_engine_one_aleph_ir
(dist distinctions/ CP2-CP4 and CLAIM_LEDGER IR-07/IR-08) on 2026-12-25.
AuthorityEffect: None. Exact integer/set arithmetic only; no floats.

Claim checked (finite, exhaustive over the stated class):
  For a finite carrier X, a finite alphabet A, a deterministic total
  transition delta : X x A -> X, a readout r : X -> {0,1} and a probe
  P subseteq X, let

    * M be the coarsest partition of X that is marked (r and P constant
      on blocks) and stable (every letter sends each block into one
      block), computed by refinement;
    * N be the partition of X by "no word over A distinguishes the two
      states" (readout or probe differ after some word; the empty word
      counts), computed by breadth-first distinguishing-word search.

  Then M == N, the quotient by M is sound (transition well defined,
  readout/probe preserved under every word up to length |X|), and the
  number of strict refinement passes is at most |X| - b0, where b0 is
  the number of blocks of the initial marked partition.

Exhaustive scope: |X| <= 3 with |A| = 2, plus |X| = 2 with |A| = 1,3
and |X| = 4 with |A| = 1.  This is a finite exhaustive check over that
scope only.  It does not establish the characterization for arbitrary
finite systems (that is the Lean theorem's role:
fm/lean/AlephIR/MarkedPartition.lean, core-only, axioms
[propext, Quot.sound]), nor anything about infinite carriers,
nondeterminism, or partial transitions.

Run: python3 aleph_ir_distinctions_check.py
Exit 0 and a printed receipt on success; AssertionError otherwise.
"""

from itertools import product


def refine(n, alphabet, delta, readout, probe):
    """Coarsest marked stable partition by refinement.

    Returns (partition_as_frozenset_of_frozensets, strict_passes).
    delta: tuple of length n * len(alphabet), delta[x * a + letter].
    """
    # initial marked partition: group by (readout, probe membership)
    groups = {}
    for x in range(n):
        key = (readout[x], x in probe)
        groups.setdefault(key, []).append(x)
    part = [tuple(sorted(v)) for v in groups.values()]
    b0 = len(part)
    strict_passes = 0
    while True:
        block_of = {}
        for i, block in enumerate(part):
            for x in block:
                block_of[x] = i
        new_part = []
        split_happened = False
        for block in part:
            sub = {}
            for x in block:
                sig = tuple(block_of[delta[x * len(alphabet) + a]]
                            for a in range(len(alphabet)))
                sub.setdefault(sig, []).append(x)
            if len(sub) > 1:
                split_happened = True
            new_part.extend(tuple(sorted(v)) for v in sub.values())
        part = new_part
        if not split_happened:
            break
        strict_passes += 1
        assert strict_passes <= n - b0, "refinement pass bound violated"
    return frozenset(frozenset(b) for b in part), strict_passes, b0


def nerode_partition(n, alphabet, delta, readout, probe):
    """Partition by 'no word distinguishes': BFS over state pairs."""
    # distinguishable pairs, seeded by readout/probe, closed under preimages
    dist = set()
    for x in range(n):
        for y in range(x + 1, n):
            if readout[x] != readout[y] or (x in probe) != (y in probe):
                dist.add((x, y))
    changed = True
    while changed:
        changed = False
        for x in range(n):
            for y in range(x + 1, n):
                if (x, y) in dist:
                    continue
                for a in range(len(alphabet)):
                    u, v = delta[x * len(alphabet) + a], delta[y * len(alphabet) + a]
                    if u != v and (min(u, v), max(u, v)) in dist:
                        dist.add((x, y))
                        changed = True
                        break
    parent = list(range(n))

    def find(z):
        while parent[z] != z:
            parent[z] = parent[parent[z]]
            z = parent[z]
        return z

    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) not in dist:
                rx, ry = find(x), find(y)
                if rx != ry:
                    parent[rx] = ry
    groups = {}
    for x in range(n):
        groups.setdefault(find(x), []).append(x)
    return frozenset(frozenset(v) for v in groups.values())


def quotient_sound(n, alphabet, delta, readout, probe, part, max_word):
    """Quotient by `part` preserves readout/probe under all words of
    length <= max_word (checked by explicit word enumeration)."""
    block_of = {}
    for i, block in enumerate(part):
        for x in block:
            block_of[x] = i
    for x in range(n):
        for y in range(n):
            if block_of[x] != block_of[y]:
                continue
            for length in range(max_word + 1):
                for word in product(range(len(alphabet)), repeat=length):
                    u, v = x, y
                    for a in word:
                        u = delta[u * len(alphabet) + a]
                        v = delta[v * len(alphabet) + a]
                    if readout[u] != readout[v] or (u in probe) != (v in probe):
                        return False
    return True


def check_scope(n, alphabet_size):
    alphabet = list(range(alphabet_size))
    count = 0
    for delta in product(range(n), repeat=n * alphabet_size):
        for readout in product((0, 1), repeat=n):
            for probe_mask in range(1 << n):
                probe = {x for x in range(n) if probe_mask >> x & 1}
                m, passes, b0 = refine(n, alphabet, delta, readout, probe)
                assert passes <= max(0, n - b0)
                ner = nerode_partition(n, alphabet, delta, readout, probe)
                assert m == ner, (n, alphabet_size, delta, readout, probe)
                assert quotient_sound(n, alphabet, delta, readout, probe, m, n)
                count += 1
    return count


def main():
    total = 0
    scopes = [(1, 1), (2, 1), (2, 2), (2, 3), (3, 2), (4, 1)]
    for n, a in scopes:
        c = check_scope(n, a)
        total += c
        print(f"scope |X|={n} |A|={a}: {c} systems, M == N, quotient sound")
    print(f"TOTAL {total} systems exhaustively checked; all assertions passed")
    print("class: finite exhaustive (stated scope only); AuthorityEffect: None")


if __name__ == "__main__":
    main()

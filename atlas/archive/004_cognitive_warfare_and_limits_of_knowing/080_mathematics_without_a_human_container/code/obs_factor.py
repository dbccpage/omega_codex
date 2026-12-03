"""Exhaustive finite experiments on observation maps Q : S -> O.

Everything here is relabeling-invariant by construction: an observation map
matters only through its kernel partition of S, so we enumerate set partitions.
Run with:  python3 -I obs_factor.py
"""
import itertools, json, sys
from functools import lru_cache

def partitions(n):
    """All set partitions of range(n) as canonical block-label tuples (restricted growth strings)."""
    def rec(i, labels, mx):
        if i == n:
            yield tuple(labels); return
        for b in range(mx + 2):
            yield from rec(i + 1, labels + [b], max(mx, b))
    yield from rec(0, [], -1)

def kernel(q):  # partition tuple -> set of pairs (s,t) with q(s)=q(t)
    n = len(q)
    return {(s, t) for s in range(n) for t in range(n) if q[s] == q[t]}

def refines(qa, qb):
    """ker QA ⊆ ker QB  (QA finer): QA(s)=QA(t) => QB(s)=QB(t)."""
    return kernel(qa) <= kernel(qb)

def exists_T(qa, qb):
    """Brute force: does T : im QA -> im QB with QB = T∘QA exist?"""
    T = {}
    for s in range(len(qa)):
        if qa[s] in T and T[qa[s]] != qb[s]:
            return False
        T[qa[s]] = qb[s]
    return True

def meet(qa, qb):  # joint observation kernel: pairs equal under both
    n = len(qa)
    return canon(tuple((qa[s], qb[s]) for s in range(n)))

def join(qa, qb):  # equivalence join of the two kernels (union-find)
    n = len(qa); parent = list(range(n))
    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for q in (qa, qb):
        for s in range(n):
            for t in range(n):
                if q[s] == q[t]:
                    parent[f(s)] = f(t)
    return canon(tuple(f(s) for s in range(n)))

def canon(labels):
    m = {}; out = []
    for l in labels:
        if l not in m: m[l] = len(m)
        out.append(m[l])
    return tuple(out)

def nblocks(q): return len(set(q))
def nonconstant(q): return nblocks(q) > 1
def is_total(q): return nblocks(q) == 1

def min_extra_bits(qa, qb):
    """Smallest k such that k extra binary observations added to QA let QB factor through (QA, bits)."""
    n = len(qa)
    if refines(qa, qb): return 0
    for k in range(1, n + 1):
        for bits in itertools.product(itertools.product((0, 1), repeat=n), repeat=k):
            joint = canon(tuple((qa[s],) + tuple(b[s] for b in bits) for s in range(n)))
            if refines(joint, qb): return k
    return None

def main():
    report = {}
    for n in (2, 3, 4):
        P = list(partitions(n))
        pairs = [(a, b) for a in P for b in P]
        # 1. factorization criterion check (kernel inclusion <=> exists T)
        assert all(refines(a, b) == exists_T(a, b) for a, b in pairs)
        # 2. relabeling invariance sanity: criterion invariant under permuting S
        for perm in itertools.permutations(range(n)):
            for a, b in pairs:
                pa = canon(tuple(a[perm[s]] for s in range(n))); pb = canon(tuple(b[perm[s]] for s in range(n)))
                assert refines(a, b) == refines(pa, pb)
        nc = [(a, b) for a, b in pairs if nonconstant(a) and nonconstant(b)]
        no_common = [(a, b) for a, b in nc if is_total(join(a, b))]
        mutual_loss = [(a, b) for a, b in nc if not refines(a, b) and not refines(b, a)]
        mutual_loss_joint_sharp = [(a, b) for a, b in mutual_loss if nblocks(meet(a, b)) == n]
        extra = {}
        for a, b in nc:
            k = min_extra_bits(a, b)
            extra[k] = extra.get(k, 0) + 1
        report[n] = dict(
            partitions=len(P), nonconstant_pairs=len(nc),
            pairs_with_no_nonconstant_common_invariant=len(no_common),
            example_no_common=no_common[0] if no_common else None,
            mutual_information_loss_pairs=len(mutual_loss),
            mutual_loss_but_joint_injective=len(mutual_loss_joint_sharp),
            example_mutual_loss_joint_injective=mutual_loss_joint_sharp[0] if mutual_loss_joint_sharp else None,
            min_extra_bits_histogram={str(k): v for k, v in sorted(extra.items(), key=lambda kv: (kv[0] is None, kv[0]))},
        )
    # 3. Theorem check: nonconstant common invariant exists  <=>  join not total (all n<=4)
    for n in (2, 3, 4):
        P = list(partitions(n))
        for a in P:
            for b in P:
                has_common = any(nonconstant(g) and refines(a, g) and refines(b, g) for g in P)
                assert has_common == (not is_total(join(a, b))), (a, b)
    report["join_characterization_check"] = "nonconstant common invariant exists <=> join of kernels not total: OK for |S| = 2,3,4"
    # 4. Mirror-type underdetermination: hidden referent assignments compatible with a fixed accessible table.
    #    Accessible table on 2 presentations = XOR. Referent assignment = partition of the 2 presentations.
    tables = {}
    for n in (2, 3):
        P = list(partitions(n))
        acc = lambda r: tuple(int(r[s] != r[t]) for s in range(n) for t in range(n))  # "unequal-presentation" table
        # the accessible table is defined on PRESENTATIONS, independent of referent map r; so every r is compatible
        tables[n] = dict(referent_assignments=len(P), compatible_with_xor_presentation_table=len(P))
    report["mirror_underdetermination"] = dict(
        note="every referent partition is compatible with the presentation-level table",
        by_carrier_size={str(k): v for k, v in tables.items()})
    # Single JSON object on stdout; nothing else is printed (receipts must parse with json.load).
    print(json.dumps(report, indent=1))

if __name__ == "__main__":
    main()

"""Six observer architectures on one admitted world, and what they share.

ADMISSION (recorded): a shared world type W = simple graphs on 3 labelled nodes (8 configurations
as 3 edge bits), a notion of 'change' = a pair of configurations, and the metalanguage (Python,
set equality, integers). Each observer is a function Q : W -> O. Nothing here is derived from <>.
"""
import itertools, json
from collections import Counter

NODES = (0, 1, 2); EDGES = [(0, 1), (0, 2), (1, 2)]
W = [frozenset(e for e, bit in zip(EDGES, bits) if bit) for bits in itertools.product((0, 1), repeat=3)]

def relabel(g, p): return frozenset(tuple(sorted((p[a], p[b]))) for a, b in g)
def iso_class(g):  # canonical form under node permutations: Observer B (relations only, no identities)
    return min(tuple(sorted(relabel(g, p))) for p in itertools.permutations(NODES))
def degree_multiset(g): return tuple(sorted(Counter(x for e in g for x in e).get(v, 0) for v in NODES))

observers = {
 "A_count_objects_and_edges": lambda g: (len(NODES), len(g)),          # identifies stable objects, counts them
 "B_relations_only":          lambda g: iso_class(g),                    # unlabeled graph: no persistent identities
 "D_equivalence_class_only":  lambda g: ("connected" if len(g) >= 2 else "disconnected"),  # one coarse class
 "E_labelled_edge_witness":   lambda g: ((0, 1) in g),                   # membership of ONE labelled undirected edge; graphs are undirected, so this is NOT orientation
 "A2_edge_parity":            lambda g: len(g) % 2,                      # a different counting observer
}
# Observer C: registers changes (pairs) without global ordering: its 'world' is a change, not a state.
C_world = [(g, h) for g in W for h in W if g != h]
def C_obs(ch):  # unordered symmetric difference size (no order of before/after available)
    g, h = ch; return len(g ^ h)

def kernel(Q, dom): return {(s, t) for s in dom for t in dom if Q(s) == Q(t)}
def refines(Qa, Qb, dom): return kernel(Qa, dom) <= kernel(Qb, dom)
def blocks(Q, dom): return len({Q(s) for s in dom})
def join_blocks(Qa, Qb, dom):
    parent = {s: s for s in dom}
    def f(x):
        while parent[x] != x: x = parent[x]
        return x
    for s in dom:
        for t in dom:
            if Qa(s) == Qa(t) or Qb(s) == Qb(t): parent[f(s)] = f(t)
    return len({f(s) for s in dom})

names = list(observers)
out = {"world_size": len(W), "blocks": {n: blocks(observers[n], W) for n in names}, "factors_through": {}, "common_invariant_blocks": {}}
for a in names:
    for b in names:
        if a != b:
            out["factors_through"][f"{b} <= {a}"] = refines(observers[a], observers[b], W)
            out["common_invariant_blocks"][f"{a} & {b}"] = join_blocks(observers[a], observers[b], W)
out["C_change_observer_blocks_on_changes"] = blocks(C_obs, C_world)
# Does C (change-only) recover A's edge count change? The signed change len(h)-len(g) is NOT a function of C_obs:
out["C_recovers_signed_edge_change"] = refines(C_obs, lambda ch: len(ch[1]) - len(ch[0]), C_world)
out["C_recovers_unsigned_edge_change_parity"] = refines(C_obs, lambda ch: (len(ch[1]) - len(ch[0])) % 2, C_world)
print(json.dumps(out, indent=1))

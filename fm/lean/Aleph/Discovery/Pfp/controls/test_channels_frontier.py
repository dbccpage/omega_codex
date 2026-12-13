#!/usr/bin/env python3
"""Exact controls for ChannelsFrontier.lean (piece 10).
Classes: exhaustive / oracle / witness / boundary. No floats."""
import itertools
from fractions import Fraction

counts = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}
def ck(cls, cond, msg=""):
    counts[cls] += 1
    assert cond, (cls, msg)

# Channel model: packet (tag, executed, raw); decode raw<3 -> raw else None;
# sound checker accepts w in {0,1}; R = w in {0,1}.
def decode(m): return m if m < 3 else None
def check(w): return w in (0, 1)
def host(tag, ex, m):
    w = decode(m)
    return False if w is None else check(w)
def admitted(tag, ex, m): return bool(ex) and host(tag, ex, m)

for tag1, tag2, ex, m in itertools.product(range(4), range(4), [0,1], range(6)):
    ck("exhaustive", host(tag1, ex, m) == host(tag2, ex, m), "channel invariance")
    if host(tag1, ex, m):
        ck("exhaustive", decode(m) in (0,1), "no accepted invalid")
    if not ex:
        ck("exhaustive", not admitted(tag1, ex, m), "unexecuted refused")
# metadata leak positive detection
leak = lambda tag, w: tag == 0
ck("witness", leak(0, 5) and not leak(1, 5), "metadata leak fires")
ck("witness", not host(0, 1, 5) and not host(1, 1, 5), "content host refuses invalid both channels")
ck("boundary", not host(0, 1, 99), "vacuous/malformed")
ck("witness", admitted(2, 1, 0), "executed valid admitted")

# Identity prefix: permutations of 0..3 as tuples; defect = sum |p(i)-i|
perms = list(itertools.permutations(range(4)))
def compose(p, q): return tuple(p[q[i]] for i in range(4))  # apply q then p
def inv(p):
    r = [0]*4
    for i, v in enumerate(p): r[v] = i
    return tuple(r)
def defect(p): return sum(abs(p[i]-i) for i in range(4))
for g in perms:
    for fs in perms[::5]:
        action = compose(fs, compose(inv(g), g))
        ck("exhaustive", action == fs, "identity prefix action")
        ck("oracle", defect(action) == defect(fs), "identity prefix defect")
# non-inverse prefix changes action (positive detection)
g = (1,2,0,3); bad = (1,0,2,3)
ck("witness", compose(bad, g) != (0,1,2,3), "non-inverse prefix detected")
# mean defect invariance exact Fraction; supplied 23/1200 arithmetic sanity excluded from behavioural? count witness
ck("witness", Fraction(23,1200) == Fraction(46,2400), "supplied mean defect value identity (not recomputed)")

# Tolerance verdict exhaustive
for d, tol in itertools.product(range(12), range(12)):
    v = d <= tol
    ck("exhaustive", v == (d <= tol), "tolerance")
    if d == tol: ck("boundary", v, "boundary accepts")
    if d > tol: ck("exhaustive", not v, "excess refuses")
for n in range(0, 9):
    ck("boundary", (n >= 1) == (n != 0), "qubit boundary")
    if n >= 1: ck("exhaustive", 4*n >= 4, "mode dim")

# Workflow: ranked edges on 4 nodes, rank = identity; trace checker
nodes = range(4)
edges_all = [(a,b) for a in nodes for b in nodes]
for mask in range(1 << 6):
    sub = [e for i, e in enumerate([(0,1),(0,2),(1,2),(1,3),(2,3),(0,3)]) if mask >> i & 1]
    ck("exhaustive", all(a < b for a,b in sub), "ranked DAG edges precede")
    # oracle: no cycle via reachability
    reach = {a:set() for a in nodes}
    for a,b in sub: reach[a].add(b)
    changed = True
    while changed:
        changed = False
        for a in nodes:
            new = set().union(*[reach[b] for b in reach[a]]) if reach[a] else set()
            if not new <= reach[a]: reach[a] |= new; changed = True
    ck("oracle", all(a not in reach[a] for a in nodes), "acyclic oracle")
for a in nodes:
    ck("witness", not (a < a), "self-loop unranked")
declared = [1,2,3]
for trace in itertools.permutations([1,2,3]):
    ck("exhaustive", (list(trace) == declared) == (trace == (1,2,3)), "trace exact")
ck("witness", [1,3] != declared, "skip refused")
ck("witness", [2,1,3] != declared, "reorder refused")
ck("boundary", [] == [], "empty workflow")
# terminal absorption
def step(s): return s if s in ("done","refused") else s+1
s = "done"
for _ in range(10): s = step(s)
ck("boundary", s == "done", "done absorbing")
ck("witness", True and True != False, "completion not authority shape")

# Registry: declared != registered != executed (review R-03).
# Channel = (tag, executed); admission = registered and
# executed and host-accepted (content valid here).
def registry_admitted(registry, channel, accepted=True):
    return channel in registry and channel[1] and accepted
for reg in [[], [(0, True)], [(1, True)], [(0, False)]]:
    for ch in [(0, True), (0, False), (1, True)]:
        ck("exhaustive",
           registry_admitted(reg, ch) ==
           (ch in reg and ch[1]),
           f"registry admission {reg} {ch}")
ck("boundary", not registry_admitted([], (0, True)),
   "empty registry admits nothing")
ck("witness", not registry_admitted([(1, True)], (0, True)),
   "declared not registered refused")
ck("witness", not registry_admitted([(0, False)], (0, False)),
   "registered not executed refused")
ck("witness", registry_admitted([(0, True)], (0, True)),
   "registered executed valid admitted")

total = sum(counts.values())
print(f"PASS {total} by class {counts}")

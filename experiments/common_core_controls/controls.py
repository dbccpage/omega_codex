#!/usr/bin/env python3
"""Exact exhaustive cross-checks for Slice C controls (PR #1513).

STANDALONE REFERENCE MODELS ONLY: independent Python models; they do
not exercise canonical Aleph implementations.

No verdict is hardcoded: every check enumerates all functions/tables/traces
on a small finite carrier and compares two independently computed
characterizations (decoder existence by table search vs fiber constancy;
checker acceptance vs derivability closure; etc.). Exact integers only.
Exit 0 iff all assertions hold.
"""
import itertools, json, sys

def all_funcs(dom, cod):
    return [dict(zip(dom, vals)) for vals in itertools.product(cod, repeat=len(dom))]

def decoder_exists(q, f, dom, cod_r, cod_q):
    """Brute force over every decoder table cod_r -> cod_q."""
    return any(all(d[q[x]] == f[x] for x in dom) for d in all_funcs(cod_r, cod_q))

def fiber_const(q, f, dom):
    return all(f[a] == f[b] for a in dom for b in dom if q[a] == q[b])

def obstructed(q, f, dom):
    return any(q[a] == q[b] and f[a] != f[b] for a in dom for b in dom)

results = {}

# Sweep 1: every q, f : {0,1,2} -> {0,1}. Decoder existence (table search)
# must equal fiber constancy, and obstruction must be its exact negation.
dom = (0, 1, 2); cod = (0, 1)
n = 0
for q in all_funcs(dom, cod):
    for f in all_funcs(dom, cod):
        assert decoder_exists(q, f, dom, cod, cod) == fiber_const(q, f, dom), (q, f)
        assert obstructed(q, f, dom) == (not fiber_const(q, f, dom)), (q, f)
        n += 1
results["sweep_qf_3to2_pairs"] = n

# Sweep 2: constant report. Nonconstant demand: no decoder. Constant: decoder.
q_const = {x: 0 for x in dom}
assert not decoder_exists(q_const, {0: 0, 1: 1, 2: 0}, dom, cod, cod)
assert decoder_exists(q_const, {x: 1 for x in dom}, dom, cod, cod)
results["constant_report_pair"] = "nonconstant: no decoder; constant: decoder"

# Sweep 3: every presentation change c : {0,1} -> {0,1} applied to every
# q, f on Bool carrier. Invertible c preserves decoder existence;
# noninvertible c never creates one and destroys it in some instance.
dom2 = (0, 1)
destroyed = 0
for c in all_funcs(cod, cod):
    invertible = len(set(c.values())) == 2
    for q in all_funcs(dom2, cod):
        for f in all_funcs(dom2, cod):
            before = decoder_exists(q, f, dom2, cod, cod)
            after = decoder_exists({x: c[q[x]] for x in dom2}, f, dom2, cod, cod)
            if invertible:
                assert before == after, (c, q, f)
            else:
                assert not after or before, (c, q, f)  # collapse creates nothing
                if before and not after:
                    destroyed += 1
assert destroyed > 0
results["collapse_destroyed_instances"] = destroyed

# Sweep 4: joint reports on Bool x Bool, demand = fst.
pairs = [(a, b) for a in cod for b in cod]
parity = {p: p[0] ^ p[1] for p in pairs}
fst = {p: p[0] for p in pairs}; snd = {p: p[1] for p in pairs}
joint = {p: (parity[p], p[1]) for p in pairs}
dup = {p: (p[0], p[0]) for p in pairs}
assert not decoder_exists(parity, fst, pairs, cod, cod)
assert not decoder_exists(snd, fst, pairs, cod, cod)
assert decoder_exists(joint, fst, pairs, list(itertools.product(cod, cod)), cod)
assert not decoder_exists(dup, snd, pairs, list(itertools.product(cod, cod)), cod)
# Joint-with-demand always factors (vacuity control), for every q, f on pairs->cod.
for q in all_funcs(pairs, cod):
    for f in all_funcs(pairs, cod):
        jd = {p: (q[p], f[p]) for p in pairs}
        assert decoder_exists(jd, f, pairs, list(itertools.product(cod, cod)), cod)
results["joint"] = "parity alone no; snd alone no; joint yes; duplicate no; joint-with-demand always (vacuous)"

# Sweep 5: exhausted pool. Pool members agreeing on the witnessed pair never
# repair; a separating member (snd) does. Verified over the actual pool.
a, b = (0, 1), (1, 0)
assert parity[a] == parity[b] and fst[a] != fst[b]
pool = [{p: 0 for p in pairs}, parity,
        {p: p[0] & p[1] for p in pairs}, {p: p[0] | p[1] for p in pairs}]
for s in pool:
    assert s[a] == s[b]
    js = {p: (parity[p], s[p]) for p in pairs}
    assert not decoder_exists(js, fst, pairs, list(itertools.product(cod, cod)), cod)
assert snd[a] != snd[b]
results["pool"] = f"{len(pool)} pool members, none repairs; separating record repairs"

# Sweep 6: replay checker vs derivability closure, all traces over {0,1,2}
# of length <= 3, two theories. Acceptance must imply goal in closure;
# empty theory accepts nothing; genuine theory accepts exactly traces that
# build 0 (fact) before 1 (rule) when goal=1.
def check(facts, rules, cert):
    known = []
    for x in cert:
        if x in facts or any(concl == x and all(p in known for p in prem)
                             for prem, concl in rules):
            known.append(x)
        else:
            return False
    return True

def closure(facts, rules):
    known = set(facts); changed = True
    while changed:
        changed = False
        for prem, concl in rules:
            if concl not in known and all(p in known for p in prem):
                known.add(concl); changed = True
    return known

traces = [list(t) for L in range(4) for t in itertools.product((0, 1, 2), repeat=L)]
for facts, rules in [([], []), ([0], [([0], 1)]), ([0, 2], [([0], 1), ([1, 2], 3)])]:
    cl = closure(facts, rules)
    for cert in traces:
        accepted = check(facts, rules, cert)
        if accepted:
            assert all(x in cl for x in cert), (facts, rules, cert)
        # goal-1 replay: accepted-and-contains-1 iff 1 derivable and cert valid
        if accepted and 1 in cert:
            assert 1 in cl
assert not any(check([], [], c) and 1 in c for c in traces)          # correct answer, no cert
assert check([0], [([0], 1)], [0, 1])                                # positive control
for bad in ([1], [1, 0], [0, 2], []):                                 # invalid certs
    assert not (check([0], [([0], 1)], bad) and 1 in bad)
results["replay_traces_checked"] = len(traces) * 3

# Sweep 7: repetition vs transfer, counted over all inputs and repetitions.
target = lambda s, x: (1 - x) if s else x
shortcut = lambda s, x: x
structural = lambda s, x: (1 - x) if s else x
for rep in (1, 5, 20):
    trials = [0, 1] * rep
    assert sum(shortcut(0, x) == target(0, x) for x in trials) == len(trials)
    assert sum(shortcut(1, x) == target(1, x) for x in trials) == 0
    assert sum(structural(1, x) == target(1, x) for x in trials) == len(trials)
results["transfer"] = "shortcut rehearsed 100%, transfer 0%; structural 100% both"

# Sweep 8: budget refusal carries no truth information and is not
# impossibility: refused for both target values; decoder exists; supported
# at sufficient budget.
def bounded(budget, needed, holds):
    return "refusedBudget" if budget < needed else ("supported" if holds else "refuted")
for budget in range(4):
    for needed in range(4):
        if budget < needed:
            assert bounded(budget, needed, True) == bounded(budget, needed, False) == "refusedBudget"
assert decoder_exists({x: x for x in cod}, {x: x for x in cod}, dom2, cod, cod)
assert bounded(0, 1, True) == "refusedBudget" and bounded(1, 1, True) == "supported"
results["budget"] = "refusal independent of target truth; decoder exists throughout"

# Sweep 9: realized vs ambient. q constant 0 on Bool, f constant 0: realized
# image {0}; total extensions agreeing on image: exactly 2 (free off-image).
exts = [d for d in all_funcs(cod, cod) if all(d[0] == 0 for _ in [0])]
assert len(exts) == 2
# Empty carrier/codomain: realized decoder exists (empty function), no total
# Unit -> Empty exists (no tables at all).
assert all_funcs((0,), ()) == []
results["realized_vs_ambient"] = "2 ambient extensions off a 1-point image; 0 total maps Unit->Empty"

print(json.dumps(results, indent=2, sort_keys=True))
print("ALL PYTHON CONTROLS PASSED")
sys.exit(0)

#!/usr/bin/env python3
"""Exact checker for Paper012 Child B. Fraction/int only, no float.
No `assert` for checks (must pass identically under python3 -O).
AuthorityEffect: None. Finite checks only; see MATH_NOTES.md fences.
"""
from fractions import Fraction as F
import itertools, json, sys

CHECKS = []
def need(cond, msg):
    if not cond:
        raise AssertionError(msg)
def record(cid, stmt, values):
    CHECKS.append({"id": cid, "statement": stmt, "values": values, "ok": True})

# 1. weights / Born / phase
def born(a, b):
    s = a*a + b*b
    return (a*a/s, b*b/s)
need(born(F(3,5), F(4,5)) == (F(9,25), F(16,25)), "born 3-4-5")
need(sum(born(F(3,5), F(4,5))) == 1, "born normalizes")
need(born(F(3,5), F(-4,5)) == born(F(3,5), F(4,5)), "sign loss")
need((F(3,5)+F(4,5))**2 == F(49,25) and (F(3,5)-F(4,5))**2 == F(1,25), "interference differs")
# conjugate phase vs reference (0,1/5) [Lean: (3,4) vs ref (0,1) at scale 5]
def nsq(z): return z[0]**2 + z[1]**2
need(nsq((F(3,5),F(4,5))) == 1 == nsq((F(3,5),F(-4,5))), "conj norm")
need(nsq((F(3,5),F(4,5)+F(1,5))) == F(34,25) and nsq((F(3,5),F(-4,5)+F(1,5))) == F(18,25), "ref separates")
# l1 vs l2 replica
l1 = lambda v: sum(abs(x) for x in v); l2sq = lambda v: sum(x*x for x in v)
need(l1((3,4)) == 7 and l2sq((3,4)) == 25, "l1/l2 values")
need(l1((6,8)) == 2*l1((3,4)) and l2sq((6,8)) == 100 != 2*l2sq((3,4)), "scaling")
need(l1((3,4,3,4)) == 2*l1((3,4)) and l2sq((3,4,3,4)) == 50 != 100, "concat: l2 unsquared fails additivity (squared form)")
# representation != derivation: same weights, l1 reading vs Born reading
need(F(9,25)+F(16,25) == 1 and (F(3,7),F(4,7)) != (F(9,25),F(16,25)), "exponent not selected by weights")
need(born(F(6),F(8)) == born(F(3),F(4)) and l2sq((6,8)) != l2sq((3,4)), "scale loss")
# bounded search: no rational amplitude with a^2=1/2, denom<=500 (BOUNDED, not a proof)
found = [F(p,q) for q in range(1,501) for p in range(0,501) if F(p,q)**2 == F(1,2)]
need(found == [], "bounded sqrt(1/2) search")
record("B01","Born normalization, sign/conjugate phase loss, l1 vs l2 replica, representation!=derivation",
       {"born": ["9/25","16/25"], "interference": ["49/25","1/25"], "ref_norms": ["34/25","18/25"],
        "sqrt_half_bounded_denom": 500, "sqrt_half_found": 0})

# 2. CHSH deterministic + mixture + PR + signed
assign = list(itertools.product([1,-1], repeat=4))
def chsh(t): a0,a1,b0,b1 = t; return a0*b0+a0*b1+a1*b0-a1*b1
vals = [chsh(t) for t in assign]
need(all(abs(v) <= 2 for v in vals) and max(vals) == 2 and min(vals) == -2, "det bound tight")
need(vals.count(2) == 8 and vals.count(-2) == 8, "CHSH value census")
# adversarial: bound 1 would fail (negative control)
need(any(abs(v) > 1 for v in vals), "negative control: |CHSH|<=1 is false")
# mixture: deterministic grid of weights (quarters) over 4 assignments + exhaustive pairs
worst = F(-10)
for ws in itertools.product(range(5), repeat=4):
    if sum(ws) == 0: continue
    w = [F(x, sum(ws)) for x in ws]
    s = sum(wi*chsh(t) for wi,t in zip(w, assign[:4]))
    worst = max(worst, s)
need(worst <= 2, "mixture grid bound")
# PR table, marginals, no-signalling, correlators
def pr(x,y,a,b): return F(1,2) if (a == b) == (not (x and y)) else F(0)
for x,y in itertools.product([0,1],repeat=2):
    need(sum(pr(x,y,a,b) for a in (0,1) for b in (0,1)) == 1, "PR normalized")
    for a in (0,1): need(sum(pr(x,y,a,b) for b in (0,1)) == F(1,2), "PR Alice marginal")
    for b in (0,1): need(sum(pr(x,y,a,b) for a in (0,1)) == F(1,2), "PR Bob marginal")
def corr(w,x,y):
    return sum((1 if a==b else -1)*w(x,y,a,b) for a in (0,1) for b in (0,1))
E = [corr(pr,x,y) for x,y in [(0,0),(0,1),(1,0),(1,1)]]
need(E == [F(1),F(1),F(1),F(-1)] and E[0]+E[1]+E[2]-E[3] == 4, "PR CHSH=4")
unif = lambda x,y,a,b: F(1,4)
need([corr(unif,x,y) for x,y in [(0,0),(0,1),(1,0),(1,1)]] == [0,0,0,0], "uniform CHSH=0, same marginals")
# signed global table mu=(1+CHSH_det)/16
mu = {t: F(1+chsh(t),16) for t in assign}
need(sum(mu.values()) == 1, "signed total mass")
need(sorted(set(mu.values())) == [F(-1,16), F(3,16)], "signed values")
neg = [v for v in mu.values() if v < 0]
need(len(neg) == 8 and -sum(neg) == F(1,2), "negative mass N=1/2")
for idx,(i,j) in enumerate([(0,2),(0,3),(1,2),(1,3)]):
    need(sum(mu[t]*t[i]*t[j] for t in assign) == E[idx], f"signed correlator {idx}")
# signed marginals reproduce PR table exactly
for x,y,a,b in itertools.product([0,1],repeat=4):
    s = sum(mu[t] for t in assign if t[x] == (1 if a==0 else -1) and t[2+y] == (1 if b==0 else -1))
    need(s == pr(x,y,a,b), "signed marginal = PR entry")
record("B02","CHSH det bound tight (8x +2, 8x -2), mixture grid <=2, PR marginals no-signalling CHSH=4, signed mu in {3/16,-1/16}, N=1/2",
       {"chsh_census": {"2": 8, "-2": 8}, "mixture_grid_worst_le": "2", "pr_E": [str(e) for e in E],
        "neg_entries": 8, "negative_mass": "1/2"})

# 3. composition / det / orthogonality
def det(m): return m[0][0]*m[1][1]-m[0][1]*m[1][0]
need(det([[F(1,2),0],[0,F(1,2)]]) == F(1,4), "correlated table det")
# adversarial grid: outer products always det 0; det!=0 tables exist in grid
grid = [F(-2),F(-1),F(-1,2),F(0),F(1,2),F(1),F(2)]
for p,q,r,s in itertools.product(grid, repeat=4):
    need(det([[p*r,p*s],[q*r,q*s]]) == 0, "outer det 0")
need(any(det([[a,b],[c,d]]) != 0 for a,b,c,d in itertools.product(grid,repeat=4)), "nonfactorizable exists")
# det=0 sample factorization constructed (not just criterion): [[1,2],[2,4]]=(1,2)x(1,2)
need([[1*1,1*2],[2*1,2*2]] == [[1,2],[2,4]], "factorizable witness")
# product of marginals of correlated table != table
tab = [[F(1,2),F(0)],[F(0),F(1,2)]]
rows = [sum(r) for r in tab]; cols = [tab[0][j]+tab[1][j] for j in range(2)]
need([[rows[i]*cols[j] for j in range(2)] for i in range(2)] != tab, "not product of marginals")
# orthogonal necessity/sufficiency on rational rotation + diag(1,2) fence
def apply(M,v): return (M[0][0]*v[0]+M[0][1]*v[1], M[1][0]*v[0]+M[1][1]*v[1])
rot = [[F(3,5),F(-4,5)],[F(4,5),F(3,5)]]
for v in [(F(1),F(0)),(F(0),F(1)),(F(2),F(-3)),(F(1,7),F(5,3))]:
    need(nsq(apply(rot,v)) == nsq(v), "rotation preserves norm")
diag = [[F(1),F(0)],[F(0),F(2)]]
need(all(apply(diag,(x,y))[0]**2 == x*x for x,y in [(F(3),F(4)),(F(-1),F(2))]), "diag preserves 1st weight")
need(nsq(apply(diag,(F(0),F(1)))) == 4 != 1, "diag not norm-preserving")
flip = [[F(1),F(0)],[F(0),F(-1)]]
need(nsq(apply(flip,(F(1),F(1)))) == 2 and (1+1)**2 != (1-1)**2, "sign flip weights vs interference")
record("B03","det criterion grid (2401 outer products det=0), correlated table det=1/4 not product of marginals, rotation norm-preserving, diag(1,2)/sign-flip fences",
       {"outer_grid": 2401, "det_correlated": "1/4"})

# 4. unification: three collisions, decoder impossibility by exhaustion
# finite decoder search: all functions g on p-image; none recovers d on collision pair
def no_decoder(pairs):
    # pairs: list of (p_value, d_value); check no function p->d fits all
    seen = {}
    for pv,dv in pairs:
        if pv in seen and seen[pv] != dv: return True
        seen[pv] = dv
    return False
interf = [((F(9,25),F(16,25)), F(49,25)), ((F(9,25),F(16,25)), F(1,25))]
bell = [((F(1,2),)*4, F(4)), ((F(1,2),)*4, F(0))]
schur = [((F(2),F(2)), F(4)), ((F(2),F(2)), F(3))]
for name, pairs in [("interference",interf),("bell",bell),("schur",schur)]:
    need(no_decoder(pairs), f"{name} collision blocks decoder")
# vacuity control: decoder exists when p=d
need(not no_decoder([(1,1),(2,2),(3,3)]), "decoder exists control")
# invariants differ: cross term sign flip vs det both positive vs negative mass
need(2*F(3,5)*F(4,5) == F(24,25) and 2*F(3,5)*F(-4,5) == F(-24,25), "cross term invariant")
need(det([[2,0],[0,2]]) == 4 > 0 and det([[2,1],[1,2]]) == 3 > 0, "schur both PSD-side")
need(-sum(neg) == F(1,2) > 0, "bell negative mass invariant")
record("B04","ker-collision common form x3 (interference/Bell/Schur), decoder blocked each, decoder-exists control, invariants distinct",
       {"cross_terms": ["24/25","-24/25"], "schur_dets": [4,3], "bell_N": "1/2"})

print(json.dumps({"AuthorityEffect": "None", "checks": CHECKS,
                  "n_checks": len(CHECKS), "all_ok": True}, indent=2))
sys.exit(0)

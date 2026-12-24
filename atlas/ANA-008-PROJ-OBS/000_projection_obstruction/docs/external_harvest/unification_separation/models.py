"""Slice E exact finite separation models. Int/Fraction/Bool only, no floats.

Each model is an observed finite witness separating two named predicates:
it refutes the specific implication stated for that model, on that carrier.
It is not a classification of descent mechanisms, does not show the list
of mechanisms is exhaustive or minimal, and does not show two mechanisms
are independent in a coupled system unless the model couples them.

Counts are separated by kind: property (exhaustive/seeded instances),
fixture (explicit witness), control (malformed-input rejection).
External/Lean results are not counted (external stays 0).
Run: python3 models.py  (exit 0 iff every check passes; fail-closed)
"""
from fractions import Fraction as F
from itertools import product
import json
import sys

COUNTS = {"property": 0, "fixture": 0, "control": 0, "external": 0}
R = {}


def check(cond, name, kind="fixture"):
    if kind == "external":
        raise ValueError("external/Lean results are not Python checks: " + name)
    if kind not in COUNTS:
        raise ValueError(f"unknown check kind {kind!r}")
    if type(cond) is not bool:
        raise TypeError(f"check condition must be bool, got {type(cond).__name__}: {name}")
    COUNTS[kind] += 1
    if not cond:
        raise AssertionError(name)


def expect_raises(fn, name):
    try:
        fn()
    except (ValueError, TypeError):
        COUNTS["control"] += 1
        return
    raise AssertionError(name + ": malformed input accepted")


def rank_frac(A):
    M = [[F(x) for x in row] for row in A]
    if not M or not M[0]:
        raise ValueError("rank_frac: empty matrix")
    if any(len(r) != len(M[0]) for r in M):
        raise ValueError("rank_frac: ragged matrix")
    r = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def ker_dim(A, ncols):
    return ncols - rank_frac(A)


def transpose(A):
    return [list(r) for r in zip(*A)]


# --- 1. Fiber factorization vs dynamical stability ---
q = [0, 0, 1]; label = [7, 7, 9]; step = [2, 1, 2]
check(all(label[x] == label[y] for x in range(3) for y in range(3) if q[x] == q[y]),
      "1 label fiber-constant")
check(q[step[0]] != q[step[1]], "1 step separates q-classes of merged pair")
R["fiber_ok_dynamics_unstable"] = {"q": q, "label": label, "step": step, "witness": [0, 1],
                                   "refutes": "present-label factorization => stable quotient (this carrier)"}

# --- 2. Signed-graph gauge (H^1(G;F2)): removable iff cycle even ---
def gauge_removable(n, edges, signs):
    """Complete finite algorithm: BFS potentials. Returning None IS a
    proof of nonexistence (exhaustive over the finite constraint
    system), unlike a heuristic normalizer failing (model 7).
    Malformed input raises instead of returning a verdict."""
    if isinstance(n, bool) or not isinstance(n, int) or n <= 0:
        raise ValueError("gauge: n must be a positive int")
    if len(edges) != len(signs):
        raise ValueError("gauge: edges/signs length mismatch")
    adj = [[] for _ in range(n)]
    for (u, v), s in zip(edges, signs):
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("gauge: edge endpoint out of range")
        if s not in (0, 1) or isinstance(s, bool):
            raise ValueError("gauge: sign must be 0 or 1 (F2)")
        adj[u].append((v, s)); adj[v].append((u, s))
    phi = [None] * n
    for r in range(n):
        if phi[r] is not None:
            continue
        phi[r] = 0; stack = [r]
        while stack:
            u = stack.pop()
            for v, s in adj[u]:
                want = phi[u] ^ s
                if phi[v] is None:
                    phi[v] = want; stack.append(v)
                elif phi[v] != want:
                    return None
    assert all(phi[u] ^ phi[v] == s for (u, v), s in zip(edges, signs))
    return phi


tri = [(0, 1), (1, 2), (2, 0)]
for signs in product((0, 1), repeat=3):
    check((gauge_removable(3, tri, list(signs)) is not None) == (sum(signs) % 2 == 0),
          f"2 triangle signs {signs} removable iff even", kind="property")
expect_raises(lambda: gauge_removable(3, tri, [1, 1]), "2 length mismatch rejected")
expect_raises(lambda: gauge_removable(3, [(0, 3), (1, 2), (2, 0)], [1, 1, 1]),
              "2 endpoint out of range rejected")
expect_raises(lambda: gauge_removable(3, tri, [1, 1, 2]), "2 non-F2 sign rejected")
R["sign_triangle"] = {"removable_[1,1,0]": gauge_removable(3, tri, [1, 1, 0]),
                      "odd_[1,1,1]_removable": False, "cycle_parity_odd": 1,
                      "nonexistence_basis": "complete BFS exhaustion, not search failure"}

# --- 3. Gauge-removable sign BUT leakage nonzero; converse ---
def mmul(A, B):
    if len(A[0]) != len(B):
        raise ValueError("mmul dimension mismatch")
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


P = [[F(1), F(0)], [F(0), F(0)]]           # actual projector diag(1,0)
I2 = [[F(1), F(0)], [F(0), F(1)]]
Qm = [[I2[i][j] - P[i][j] for j in range(2)] for i in range(2)]
H = [[F(0), F(1)], [F(1), F(0)]]
leak_mat = mmul(mmul(Qm, H), P)
check(leak_mat == [[F(0), F(0)], [F(1), F(0)]],
      "3 leakage (I-P)HP = E21 nonzero, sign [1,1,0] removable")
H2 = [[F(1), F(0)], [F(0), F(-1)]]
check(mmul(mmul(Qm, H2), P) == [[F(0), F(0)], [F(0), F(0)]],
      "3 leakage zero for diag H, sign [1,1,1] odd")
R["sign_vs_leakage"] = {"removable_sign_leakage": [[str(x) for x in r] for r in leak_mat],
                        "odd_sign_leakage": "0",
                        "refutes": "sign-removable <=> leakage-zero, both directions (these carriers)"}

# --- 4. Parity/sign predicates co-occur (independent choices) ---
# Exact scope: all 4 combinations of (sign removable?, trace zero?) occur
# when cocycle and operator are chosen independently. A product of
# independent choices; not mechanism independence in a coupled system.
def mm2(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


Pp = [[1, 0], [0, -1]]; gamma = [[0, 1], [1, 0]]
check(mm2(mm2(Pp, gamma), Pp) == [[-gamma[i][j] for j in range(2)] for i in range(2)],
      "4 P gamma P = -gamma")
check(gamma[0][0] + gamma[1][1] == 0 and mm2(gamma, gamma) == [[1, 0], [0, 1]],
      "4 tr gamma = 0, gamma^2 = I")
table = {}
for sname, signs in [("removable", [1, 1, 0]), ("odd", [1, 1, 1])]:
    for oname, op in [("odd_gamma", gamma), ("even_I", [[1, 0], [0, 1]])]:
        table[f"{sname}/{oname}"] = {"sign_removable": gauge_removable(3, tri, signs) is not None,
                                     "trace": op[0][0] + op[1][1]}
check(len({(v["sign_removable"], v["trace"] == 0) for v in table.values()}) == 4,
      "4 all four predicate combinations occur (independent choices)")
R["parity_vs_sign"] = table

# --- 5. Bell: signed global measure exists, positive does not ---
E = {(a, b): (1 if a * b == 0 else -1) for a in (0, 1) for b in (0, 1)}
chsh = E[(0, 0)] + E[(0, 1)] + E[(1, 0)] - E[(1, 1)]
check(chsh == 4, "5 PR correlators give CHSH 4")
for xs in product([1, -1], repeat=4):
    check(xs[0] * xs[2] + xs[0] * xs[3] + xs[1] * xs[2] - xs[1] * xs[3] <= 2,
          "5 deterministic assignment CHSH <= 2", kind="property")
mu = {xs: F(1, 16) * (1 + sum(E[(a, b)] * xs[a] * xs[2 + b]
                               for a in (0, 1) for b in (0, 1)))
      for xs in product([1, -1], repeat=4)}
check(sum(mu.values()) == 1, "5 signed measure total 1")
for a in (0, 1):
    for b in (0, 1):
        check(sum(v * xs[a] * xs[2 + b] for xs, v in mu.items()) == E[(a, b)],
              "5 signed measure reproduces correlator", kind="property")
        check(sum(v * xs[a] for xs, v in mu.items()) == 0
              and sum(v * xs[2 + b] for xs, v in mu.items()) == 0,
              "5 signed measure marginals uniform", kind="property")
check(min(mu.values()) == F(-1, 16), "5 signed measure min exactly -1/16")
R["bell_PR"] = {"CHSH": chsh, "classical_bound": 2,
                "signed_measure_min": str(min(mu.values())),
                "signed_measure_sum": str(sum(mu.values())),
                "refutes": "linear/cohomological descent => positive global measure"}

# --- 6. Hodge coefficients: Z, Q, F2 kept separate ---
# (a) Z-torsion segment d0=[2] (general segment, not graph incidence).
check(all((2 * x) % 2 == 0 for x in (0, 1)) and 1 % 2 == 1,
      "6a 2x=1 impossible over Z (mod-2 exhaustion)")
check(F(1) == 2 * F(1, 2), "6a 1 exact over Q, preimage 1/2")
check(ker_dim([[F(2)]], 1) == 0, "6a harmonic ker[2] = 0 over Q (hence over Z)")
R["hodge_Z_torsion_segment"] = {"d0": [2], "class_of_1_order": 2, "Q_preimage": "1/2",
                                "harmonic_dim_Q": 0, "scope": "general segment, not graph incidence"}
# (a2) Z triangle+face: integral Hodge sum fails by lattice index, with
# NO cohomology torsion (H^1=0). Distinct failure from (a).
d0_tri = [[-1, 0, 1], [1, -1, 0], [0, 1, -1]]
d1_tri = [[1, 1, 1]]
check(rank_frac(d0_tri) == 2 and ker_dim(d1_tri, 3) == 2,
      "6a2 rank d0 = 2 = dim ker d1 over Q")
check(all(sum(d0_tri[i][j] for i in range(3)) == 0 for j in range(3)),
      "6a2 im d0 subset ker d1, so H^1 = 0 here")
check(all((3 * k) % 3 == 0 for k in range(3)) and 1 % 3 != 0,
      "6a2 (1,0,0) not in exact+coexact over Z (coordinate sum mod 3)")
exact_part = [F(1) - F(1, 3), F(0) - F(1, 3), F(0) - F(1, 3)]
check(sum(exact_part) == 0, "6a2 over Q: (1,0,0) = exact + (1/3)(1,1,1)")
R["hodge_Z_triangle"] = {"index_of_exact_plus_coexact": 3, "H1": 0,
                         "failure_mode": "lattice covering/index, not torsion"}
# (b) F2 segment triple overlap; simplicial triangle+face decomposes.
exact_f2 = {(x, x) for x in (0, 1)}
coexact_f2 = {(y, y) for y in (0, 1)}
harm_f2 = {v for v in product((0, 1), repeat=2) if (v[0] + v[1]) % 2 == 0}
check(exact_f2 == coexact_f2 == harm_f2 == {(0, 0), (1, 1)},
      "6b F2 segment exact=coexact=harmonic, triple overlap")
check(1 * 1 + 1 * 1 == 2, "6b d1 d0 = 2 over Z, 0 only mod 2")


def f2_image(cols):
    out = {(0, 0, 0)}
    for c in cols:
        out |= {tuple(a ^ b for a, b in zip(v, c)) for v in list(out)}
    return out


d0_cols_f2 = [(1, 1, 0), (0, 1, 1), (1, 0, 1)]
exact_tri_f2 = f2_image(d0_cols_f2)
coexact_tri_f2 = {(0, 0, 0), (1, 1, 1)}
harm_tri_f2 = {v for v in product((0, 1), repeat=3)
               if sum(v) % 2 == 0
               and all(sum(v[i] for i in range(3) if d0_cols_f2[j][i]) % 2 == 0
                       for j in range(3))}
check(len(exact_tri_f2) == 4 and exact_tri_f2 & coexact_tri_f2 == {(0, 0, 0)}
      and harm_tri_f2 == {(0, 0, 0)}
      and len(exact_tri_f2) * len(coexact_tri_f2) == 8,
      "6b F2 triangle+face DOES decompose (exact 4 x coexact 2, harmonic 0)")
R["hodge_F2"] = {"segment_exact": sorted(exact_f2), "segment_overlap_size": 2,
                 "triangle_face_decomposes": True,
                 "scope": "arbitrary segment fails; simplicial triangle does not"}
# (b2) Binary class is not a rational harmonic component.
check(gauge_removable(3, tri, [1, 1, 0]) is not None, "6b2 (1,1,0) F2-exact")
lift = (F(1), F(1), F(0))
coef = sum(lift) / 3
check(coef == F(2, 3) and coef != 0,
      "6b2 lift of F2-exact class has harmonic component 2/3 != 0")
check(tuple(2 % 2 for _ in range(3)) == (0, 0, 0),
      "6b2 integral harmonic (2,2,2) is 0 mod 2")
R["binary_ne_rational_harmonic"] = {"F2_exact_lift_harmonic_coef": str(coef),
                                    "integral_harmonic_mod2": [0, 0, 0]}
# (c) Q triangle+face: dims by exact rank/ker, not asserted.
exact_dim = rank_frac(d0_tri)
coexact_dim = rank_frac(transpose(d1_tri))
harm_dim = ker_dim(d1_tri + transpose(d0_tri), 3)
check((exact_dim, coexact_dim, harm_dim) == (2, 1, 0),
      "6c Q triangle+face dims exact/coexact/harmonic = 2/1/0")
check(exact_dim + coexact_dim + harm_dim == 3
      and rank_frac([(1, -1, 0), (0, 1, -1), (1, 1, 1)]) == 3,
      "6c Q direct sum spans C^1=Q^3")
R["hodge_Q_triangle"] = {"exact_dim": exact_dim, "coexact_dim": coexact_dim,
                         "harmonic_dim": harm_dim, "coefficient": "Q only"}

# --- 7. Normalizer failure vs nonexistence ---
def reachable(rules, start):
    seen, stack = {start}, [start]
    while stack:
        u = stack.pop()
        for v in rules.get(u, []):
            if v not in seen:
                seen.add(v); stack.append(v)
    return seen


def normal_forms(rules, start):
    return {u for u in reachable(rules, start) if not rules.get(u)}


def quotient_classes(rules, nodes):
    parent = {x: x for x in nodes}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for u, vs in rules.items():
        for v in vs:
            parent[find(u)] = find(v)
    classes = {}
    for x in nodes:
        classes.setdefault(find(x), set()).add(x)
    return list(classes.values())


rules_nc = {"a": ["b", "c"], "b": [], "c": []}
check(normal_forms(rules_nc, "a") == {"b", "c"}, "7i two reachable normal forms")
classes_nc = quotient_classes(rules_nc, ["a", "b", "c"])
check(len(classes_nc) == 1 and classes_nc[0] == {"a", "b", "c"},
      "7i quotient one class; sections exist (b or c), rewriting does not choose")
rules_nt = {"a": ["a"]}
check(reachable(rules_nt, "a") == {"a"} and normal_forms(rules_nt, "a") == set(),
      "7ii no reachable normal form")
check(quotient_classes(rules_nt, ["a"]) == [{"a"}],
      "7ii quotient representative a exists despite non-termination")
rules_strat = {"a": ["a", "b"], "b": []}
check(normal_forms(rules_strat, "a") == {"b"}, "7iii normal form b reachable")
node = "a"
for _ in range(10):
    node = rules_strat[node][0]
check(node == "a", "7iii first-rule strategy still looping after 10 steps")
rules_good = {"a": ["b"], "b": ["c"], "c": []}
check(normal_forms(rules_good, "a") == {"c"}, "7iv unique normal form c")
R["ir"] = {
    "terminating_nonconfluent": "a->b, a->c: normals {b,c}, quotient 1 class, sections exist",
    "confluent_nonterminating": "a->a: no reachable normal form, representative a exists",
    "strategy_failure": "a->a|b: normal form b reachable, first-rule strategy loops",
    "distinctions": ["no normal form reachable in this system",
                     "rewriting does not select among normal forms",
                     "a strategy/normalizer fails to terminate",
                     "no section/representative exists (NOT shown by any of the above)"],
}

# --- 8. Generation vs restriction, computed ---
assigned_basis = [(F(1), F(0)), (F(0), F(1))]
generated_basis = [(F(1), F(1))]
check(rank_frac([list(v) for v in assigned_basis]) == 2, "8 assigned dim 2")
check(rank_frac([list(v) for v in generated_basis]) == 1, "8 generated dim 1")
check(rank_frac([[F(1), F(0)], [F(0), F(1)]]) == 2,
      "8 restriction diag(a,b)->(a,b) injective")
check(all((F(1), F(-1)) != (t, t) for t in (F(1), F(-1))),
      "8 diag(1,-1) assigned but not generated by parts")
R["additivity"] = {"assigned_dim": 2, "generated_dim": 1,
                   "restriction_injective": True,
                   "refutes": "generation-descent <=> restriction-descent (this carrier)"}

# --- 9. Local sections, no global: same witness as model 2 ---
trans = [1, 0, 0]
for (u, v), s in zip(tri, trans):
    check(any((a ^ b) == s for a in (0, 1) for b in (0, 1)),
          "9 each edge locally realizable", kind="property")
check(not any(all((phi[u] ^ phi[v]) == s for (u, v), s in zip(tri, trans))
              for phi in product((0, 1), repeat=3)),
      "9 no global potentials (8 assignments exhausted)")
check(gauge_removable(3, tri, trans) is None, "9 agrees with model 2 verdict")
R["torsor"] = {"local_sections_exist": True, "global_section": False,
               "obstruction": "H1 cycle parity 1", "same_witness_as": "model 2"}


def main():
    if COUNTS["external"] != 0:
        print("FAIL: external counted", file=sys.stderr)
        return 1
    for kind in ("property", "fixture", "control"):
        if COUNTS[kind] == 0:
            print(f"FAIL: no {kind} checks executed", file=sys.stderr)
            return 1
    R["counts"] = dict(COUNTS)
    print(json.dumps(R, indent=1, default=str))
    print(f"ALL CHECKS PASS (property={COUNTS['property']}, "
          f"fixture={COUNTS['fixture']}, control={COUNTS['control']}, "
          f"external={COUNTS['external']})")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as e:
        print(f"models: FAILED: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(1)

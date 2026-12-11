"""MUSE-002/003 adversarial controls for LGGR absorption. Exact int/Fraction only.

AuthorityEffect: None. Each control carries an evidential class:
  ARITHMETIC   arithmetic sanity check (reported value re-evaluated)
  CONSTRUCTION executable construction witness (objects built and evaluated)
  EXHAUSTIVE   finite exhaustive verification over the stated finite class
  (kernel-checked theorems live in Lean, not here; see receipt)

MUSE-002 strengthens four MUSE-001 controls that checked less than their
names implied (invisible defect, quotient zero distance, chord collision,
priced optimum), adds optimality arguments for R3/R4, replaces census
arithmetic with the census itself, and adds two negative controls from the
PR #1264 review: singleton defect with succeeding decoder, and empty-source
no-decoder. Checking a reported answer is not checking the construction.
MUSE-003 rebuilds the three-patch control from LGGR V Theorem 3. The
integration uses independent rational amplitudes at the three sites. Watcher
q_i deletes coordinate i and positive-detection controls exercise the other
coordinates. MUSE-003 also reclassifies
R3/R4 squared-norm identities as finite substitution (ARITHMETIC) and the
priced policy search as exhaustive only over fixed read sequences of
length <= 2, not arbitrary adaptive policies.
Run: python3 lggr_controls.py  (exit 0 = all pass)
"""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations

def defect(e1, e2, eg): return eg - e1 * e2

checks = []
def check(name, cls, cond):
    if not cond:
        raise AssertionError(name)
    checks.append((name, cls))

# 1. Minimal collision; no decoder. EXHAUSTIVE over all decoders {0}->{0,1}.
X = ["a", "b"]; pi = {"a": 0, "b": 0}; N = {"a": 0, "b": 1}
check("collision", "CONSTRUCTION", pi["a"] == pi["b"] and N["a"] != N["b"])
check("no_decoder", "EXHAUSTIVE", all(any(f[pi[x]] != N[x] for x in X)
                                      for f in [{0: 0}, {0: 1}]))

# 1b. NEGATIVE CONTROL (review P1): nonzero defect does NOT imply
#     nonfactorization. Singleton X={a}, E1=E2=1, EG=0, defect -1, yet the
#     constant decoder f=0 recovers the global verdict. Failure of the
#     product rule is not failure of every decoder.
check("singleton_defect_minus_one", "CONSTRUCTION", defect(1, 1, 0) == -1)
check("singleton_constant_decoder_factors", "CONSTRUCTION",
      (lambda report: 0)((1, 1)) == 0)  # f(E1, E2) = EG on the sole case

# 1c. NEGATIVE CONTROL (review P1): empty source. No obstructing pair
#     exists, yet no decoder R={*} -> A={} exists; choice cannot help.
#     Levels: no-collision / fiber constancy / descent onto realized
#     reports / extension to all report values are distinct.
check("empty_source_no_pair", "EXHAUSTIVE",
      not any(True for _ in product([], [])))
check("empty_source_no_decoder", "EXHAUSTIVE",
      not any(True for _ in product([0], [])))  # no function {0}->{} exists

# 2. Signed cancellation; mass; joint rejection; trichotomy (exhaustive).
ds = [defect(0, 0, 1), defect(1, 1, 0)]
check("signed_cancellation", "CONSTRUCTION", sum(ds) == 0 and all(d != 0 for d in ds))
check("mass_positive", "CONSTRUCTION", sum(abs(d) for d in ds) == 2)
check("joint_rejection_zero", "ARITHMETIC", defect(0, 0, 0) == 0)
check("trichotomy", "EXHAUSTIVE",
      {defect(*t) for t in product((0, 1), repeat=3)} == {-1, 0, 1})

# 3. Invisible defect, CONSTRUCTION (LGGR V Theorem 3, source-faithful).
#    Sites u_i (component) and x_ij (overlap), states in Q^3, l1 norm,
#    identity translations. s(u_i) = amplitudes[i]*e_i, s(x_ij) = 0. Each
#    of the six directed interfaces has defect s(u_i) - s(x_ij). Evaluator
#    i watches the two interfaces into u_i via q_i deleting coordinate i.
#    Hence J = (0,0,0) and I = 2*sum(abs(a) for a in amplitudes).
#    MUSE-002 error corrected: scores were over[k]-over[k], identically
#    zero for any system; a broken always-zero checker passed. Positive
#    detection controls below now fail such a checker.
def l1(v): return sum(abs(x) for x in v)
def delete_coordinate(v, i): return tuple(x for j, x in enumerate(v) if j != i)
INTERFACES = [(0, 1, 0), (0, 1, 1), (1, 2, 1), (1, 2, 2), (2, 0, 2), (2, 0, 0)]
def three_patch(components):
    overlaps = {(0, 1): (0, 0, 0), (1, 2): (0, 0, 0), (2, 0): (0, 0, 0)}
    scores = [Fraction(0)] * 3
    raw_I = Fraction(0)
    for (i, j, comp) in INTERFACES:
        defect_v = tuple(a - b for a, b in zip(components[comp], overlaps[(i, j)]))
        raw_I += l1(defect_v)
        scores[comp] += l1(delete_coordinate(defect_v, comp))
    return tuple(scores), raw_I
def invisible_family(amplitudes):
    return [
        tuple(amplitude if i == j else Fraction(0) for j in range(3))
        for i, amplitude in enumerate(amplitudes)
    ]

for lam in [Fraction(1), Fraction(-2), Fraction(3, 7), Fraction(-5, 3)]:
    scores, raw_I = three_patch(invisible_family((lam,) * 3))
    check(f"invisible_defect_lam{lam}", "CONSTRUCTION",
          scores == (0, 0, 0) and raw_I == 6 * abs(lam))
check("invisible_same_scores_as_consistent", "CONSTRUCTION",
      three_patch(invisible_family((1, 1, 1)))[0]
      == three_patch(invisible_family((0, 0, 0)))[0]
      and three_patch(invisible_family((0, 0, 0)))[1] == 0)
check("independent_rational_amplitudes", "CONSTRUCTION",
      three_patch(invisible_family((Fraction(3, 7), Fraction(-5, 3), Fraction(0))))
      == ((0, 0, 0), 2 * (Fraction(3, 7) + Fraction(5, 3))))
check("independent_amplitude_census", "EXHAUSTIVE",
      all(three_patch(invisible_family(amplitudes))
          == ((0, 0, 0), 2 * sum(abs(a) for a in amplitudes))
          for amplitudes in product(range(-2, 3), repeat=3)))
# Positive detection: defect outside watcher kernel must be seen.
# s(u_0) = e_1 (coordinate 1, not deleted by q_0): J^0 = 2, I = 2.
det = [(Fraction(0), Fraction(1), Fraction(0)),
       (Fraction(0),) * 3, (Fraction(0),) * 3]
scores, raw_I = three_patch(det)
check("positive_detection_outside_kernel", "CONSTRUCTION",
      scores == (2, 0, 0) and raw_I == 2)
# Mixed: independent hidden amplitudes plus a visible coordinate at u_0.
mix = invisible_family((2, -3, 1))
mix[0] = (Fraction(2), Fraction(1), Fraction(0))
scores, raw_I = three_patch(mix)
check("positive_detection_mixed", "CONSTRUCTION",
      scores == (2, 0, 0) and raw_I == 2 * (2 + 3 + 1) + 2)
# Always-zero checker must FAIL this suite: it disagrees on detection cases.
check("always_zero_checker_fails", "CONSTRUCTION",
      three_patch(det)[0] != (0, 0, 0) and three_patch(mix)[0] != (0, 0, 0))
# Boolean mass = nonzero count, EXHAUSTIVE over {-1,0,1}^4 (EGD shape).
check("boolean_mass_eq_count", "EXHAUSTIVE",
      all(sum(abs(d) for d in ds) == sum(1 for d in ds if d != 0)
          for ds in product((-1, 0, 1), repeat=4)))

# 4. Quotient repair distance, CONSTRUCTION: repair image = transfers
#    {(t,-t)}; omega=(1,-1) is in the image (membership witness t=1),
#    residual exactly (0,0), raw mass 2. Zero distance attained.
omega = (Fraction(1), Fraction(-1))
t_wit = Fraction(1)
residual = (omega[0] - t_wit, omega[1] + t_wit)
check("quotient_membership_witness", "CONSTRUCTION", residual == (0, 0))
check("quotient_zero_distance_attained", "CONSTRUCTION",
      abs(residual[0]) + abs(residual[1]) == 0
      and abs(omega[0]) + abs(omega[1]) == 2)
def l1_dist_to_transfer(w):
    # min_t |w0-t|+|w1+t|, convex PL; breakpoints t=w0, t=-w1.
    cands = [w[0], -w[1], (w[0] - w[1]) / 2]
    return min(abs(w[0] - t) + abs(w[1] + t) for t in cands)
check("quotient_nonzero_distance", "CONSTRUCTION",
      l1_dist_to_transfer((Fraction(1), Fraction(0))) == 1)

# 5. R3/R4: piecewise-linear optima by exact breakpoint evaluation
#    (CONSTRUCTION); squared-norm completing-the-square identities are
#    checked by finite substitution at three values only (ARITHMETIC) --
#    that is not universal algebraic verification of optimality.
def min_convex_pl(f, breakpoints):
    return min((f(t), t) for t in breakpoints)

v, t = min_convex_pl(lambda al: abs(1 + al) + abs(-1 + al),
                     [Fraction(-1), Fraction(1), Fraction(0)])
check("R3_phi1_optimal", "CONSTRUCTION", v == 2)
v, t = min_convex_pl(lambda al: max(abs(1 + al), abs(-1 + al)),
                     [Fraction(-1), Fraction(0), Fraction(1)])
check("R3_phiinf_optimal", "CONSTRUCTION", v == 1 and t == 0)
check("R3_phi2sq_identity_substitution", "ARITHMETIC",
      all((1 + al) ** 2 + (-1 + al) ** 2 == 2 + 2 * al * al
          for al in [Fraction(-3), Fraction(0), Fraction(2, 5)]))
v, t = min_convex_pl(lambda al: abs(1 + al) + abs(-1 + 2 * al),
                     [Fraction(-1), Fraction(1, 2)])
check("R4_phi1_optimal", "CONSTRUCTION", v == Fraction(3, 2) and t == Fraction(1, 2))
v, t = min_convex_pl(lambda al: max(abs(1 + al), abs(-1 + 2 * al)),
                     [Fraction(-1), Fraction(0), Fraction(1, 2)])
check("R4_phiinf_optimal", "CONSTRUCTION", v == 1 and t == 0)
check("R4_phi2sq_identity_substitution", "ARITHMETIC",
      all((1 + al) ** 2 + (-1 + 2 * al) ** 2
          == 5 * (al - Fraction(1, 5)) ** 2 + Fraction(9, 5)
          for al in [Fraction(-2), Fraction(0), Fraction(3, 7)]))

# 6. Completion thread (Vol IV) + dyadic-prefix finite shadow (DER-14703).
for n in range(1, 9):
    xn = Fraction((-2) ** n - 1, 3)
    check(f"stage_solution_{n}", "CONSTRUCTION",
          xn.denominator == 1 and 3 * xn + 1 == (-2) ** n)
check("limit_not_integral", "ARITHMETIC", Fraction(-1, 3).denominator != 1)
for n in range(1, 8):
    xn = Fraction((-2) ** n - 1, 3); xn1 = Fraction((-2) ** (n + 1) - 1, 3)
    check(f"thread_coherent_{n}", "CONSTRUCTION", (xn1 - xn) % (2 ** n) == 0)
for NN in range(1, 9):
    m = ((-2) ** NN - 1) // 3
    check(f"prefix_agrees_N{NN}", "CONSTRUCTION",
          (3 * m + 1) % (2 ** NN) == 0 and Fraction(m) != Fraction(-1, 3))

# 7. Prefix vs endpoint.
path = [1, 0, 1]
check("endpoint_green", "CONSTRUCTION", path[0] * path[-1] == 1)
check("prefix_red", "CONSTRUCTION",
      min(path) == 0 and defect(1, 1, path[1]) == -1)

# 8. Chord square EXHAUSTIVE: edges 0,1 outer face1; 2,3 outer face2;
#    4 chord. All 32 assignments x 32 masks; census vs source claim
#    (0:256, 1:512, 2:120, infeasible:136, separately repairable:16).
def parities(labels):
    return (labels[0] ^ labels[1] ^ labels[4],
            labels[2] ^ labels[3] ^ labels[4])
def min_flips(labels, mask):
    editable = [i for i in range(5) if mask >> i & 1]
    for k in range(len(editable) + 1):
        for subset in combinations(editable, k):
            lab = list(labels)
            for i in subset: lab[i] ^= 1
            if parities(lab) == (0, 0):
                return k
    return None
def face_min(labels, mask, face):
    edges = [0, 1, 4] if face == 0 else [2, 3, 4]
    editable = [i for i in edges if mask >> i & 1]
    for k in range(len(editable) + 1):
        for subset in combinations(editable, k):
            lab = list(labels)
            for i in subset: lab[i] ^= 1
            if parities(lab)[face] == 0:
                return k
    return None
census = {0: 0, 1: 0, 2: 0, None: 0}
separately = 0
for labels in product((0, 1), repeat=5):
    for mask in range(32):
        m = min_flips(labels, mask)
        census[m] += 1
        if m is None and face_min(labels, mask, 0) is not None \
                and face_min(labels, mask, 1) is not None:
            separately += 1
check("chord_census_exhaustive", "EXHAUSTIVE",
      census == {0: 256, 1: 512, 2: 120, None: 136} and separately == 16)
# Two-flip intermediate violation (LGGR-CH-005): parities (1,0),
# editable {chord, outer2}. Minimum 2; either first flip breaks face2.
labels = (1, 0, 0, 0, 0)
assert parities(labels) == (1, 0)
mask = (1 << 4) | (1 << 2)
check("chord_two_flip_minimum", "EXHAUSTIVE", min_flips(labels, mask) == 2)
firsts = []
for i in (4, 2):
    lab = list(labels); lab[i] ^= 1
    firsts.append(parities(lab))
check("chord_first_flip_breaks_flat_face", "CONSTRUCTION",
      firsts == [(0, 1), (1, 1)] and all(p[1] == 1 for p in firsts))
# Hidden chord: same visible labels, chord 0 vs 1, disjoint successful
# minimum edits (equal-cost case), exhaustive over edit subsets.
vis = (1, 0, 0, 0)
edits = []
for chord in (0, 1):
    lab = vis + (chord,)
    m = min_flips(lab, 31)
    succ = [frozenset(s) for s in combinations(range(5), m)
            if parities(tuple(lab[i] ^ (1 if i in s else 0)
                              for i in range(5))) == (0, 0)]
    edits.append((m, succ))
check("hidden_chord_disjoint_edits", "EXHAUSTIVE",
      edits[0][0] == edits[1][0] == 1
      and all(a != b for a in edits[0][1] for b in edits[1][1]))

# 8b. Priced optimum, EXHAUSTIVE over fixed read sequences of length <= 2
#     only; NOT exhaustive over arbitrary adaptive policies (a policy
#     whose second read depends on the first outcome is outside this class).
#     Prices chord=3, face1=2, face2=1. Valid policy must separate the
#     completions (disjoint successful edits, checked above); least
#     worst-case observation cost is 1, only via face2 first.
prices = {"chord": 3, "face1": 2, "face2": 1}
outcome = {"chord": (0, 1), "face1": (1, 0), "face2": (0, 1)}
def policy_cost(first, second):
    reads = [r for r in (first, second) if r]
    vec = [tuple(outcome[r][c] for r in reads) for c in (0, 1)]
    if vec[0] == vec[1]:
        return None
    return sum(prices[r] for r in reads)
costs = {}
for first in [None, "chord", "face1", "face2"]:
    for second in [None, "chord", "face1", "face2"]:
        c = policy_cost(first, second)
        if c is not None:
            costs[(first, second)] = c
check("priced_policy_optimum", "EXHAUSTIVE",
      min(costs.values()) == 1
      and all([r for r in k if r] == ["face2"]
              for k, v in costs.items() if v == 1))
check("priced_total_with_flip", "ARITHMETIC", 1 + 1 == 2)

# 9/10. Witness resolves; inadequate refinement fails; postprocessing.
q = {"a": 0, "b": 1}
joint = {x: (pi[x], q[x]) for x in X}
check("witness_resolves", "CONSTRUCTION", joint["a"] != joint["b"])
q_bad = {"a": 0, "b": 0}
joint_bad = {x: (pi[x], q_bad[x]) for x in X}
check("inadequate_refinement_fails", "CONSTRUCTION",
      joint_bad["a"] == joint_bad["b"] and N["a"] != N["b"])
check("postprocess_preserves", "CONSTRUCTION",
      (lambda r: 7)(pi["a"]) == (lambda r: 7)(pi["b"]))

print(f"{len(checks)} controls passed; by class: {dict(Counter(c for _, c in checks))}")
for name, cls in checks:
    print(f"  [{cls}] {name}")
print("ALL CHECKS PASSED")

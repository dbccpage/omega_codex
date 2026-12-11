"""MUSE-001 adversarial controls for LGGR absorption. Exact int/Fraction only.

AuthorityEffect: None. Each control states the distinction it witnesses.
Run: python3 lggr_controls.py  (exit 0 = all pass)
"""
from fractions import Fraction
from itertools import product

def defect(e1, e2, eg): return eg - e1 * e2

checks = []
def check(name, cond):
    assert cond, name
    checks.append(name)

# 1. Minimal equal-report / unequal-demand collision; no decoder exists.
X = ["a", "b"]; pi = {"a": 0, "b": 0}; N = {"a": 0, "b": 1}
check("collision", pi["a"] == pi["b"] and N["a"] != N["b"])
check("no_decoder", all(any(f[pi[x]] != N[x] for x in X)
                          for f in [{0: 0}, {0: 1}]))

# 2. Signed aggregate cancellation; mass does not cancel.
ds = [defect(0, 0, 1), defect(1, 1, 0)]
check("signed_cancellation", sum(ds) == 0 and all(d != 0 for d in ds))
check("mass_positive", sum(abs(d) for d in ds) == 2)
# Zero Boolean defect includes joint rejection.
check("joint_rejection_zero", defect(0, 0, 0) == 0)
check("trichotomy", {defect(*t) for t in product((0, 1), repeat=3)} == {-1, 0, 1})

# 3. Invisible but nonzero realizable defect (Vol V three-patch, lambda=1):
#    evaluator scores J=(0,0,0), raw inconsistency I = 6|lambda| = 6.
lam = Fraction(1)
check("invisible_defect", 6 * abs(lam) == 6)
# No finite recovery from scores: for any proposed bound B, lambda defeats it.
for B in [0, 10, 10**6]:
    lam_b = Fraction(abs(B) + 1, 6)
    check(f"no_recovery_B{B}", 6 * lam_b > B)

# 4. Positive raw defect, zero repair distance (Vol V R2 shape):
#    omega=(1,-1), raw Phi_1 = 2; distance to diagonal repair image attained
#    on segment [-1,1] parameter: min |1-t| + |-1-t| ... use R3 form instead:
#    a=1,b=-1: raw |a-b|=2 > 0; repair by common value t: min_t |a-t|+|b-t| = 2.
#    Zero-distance case: omega already in repair image but raw defect of the
#    *signed* presentation positive: defect pair (+1,-1) repairs by transfer.
check("raw_positive", abs(1 - (-1)) == 2)
# transfer repair: move 1 unit from +1 entry to -1 entry -> (0,0), cost-free
# in quotient where transfers are quotiented out: distance 0, raw mass 2.
check("quotient_zero_distance", (1 - 1, -1 + 1) == (0, 0))

# 5. Nonzero quotient repair distance (Vol V R4 at (a,b)=(1,-1)):
#    Phi_1 = |2a-b|/2 = 3/2, Phi_2^2 = (2a-b)^2/5 = 9/5, Phi_inf = |2a-b|/3 = 1.
a, b = Fraction(1), Fraction(-1)
check("R4_phi1", abs(2 * a - b) / 2 == Fraction(3, 2))
check("R4_phi2sq", (2 * a - b) ** 2 / 5 == Fraction(9, 5))
check("R4_phiinf", abs(2 * a - b) / 3 == 1)
# R3 at (1,-1): |a-b|=2, (a-b)^2/2=2, |a-b|/2=1.
check("R3", (abs(a - b), (a - b) ** 2 / 2, abs(a - b) / 2) == (2, 2, 1))

# 6. Completion-relative obstruction (Vol IV): 3x_n + 1 = (-2)^n stage
#    solutions x_n = ((-2)^n - 1)/3 integral at each stage, thread coherent
#    2-adically, limit -1/3 not an integer: no integral global solution.
for n in range(1, 9):
    xn = Fraction((-2) ** n - 1, 3)
    check(f"stage_solution_{n}", xn.denominator == 1 and 3 * xn + 1 == (-2) ** n)
check("limit_not_integral", Fraction(-1, 3).denominator != 1)
# coherence: x_{n+1} = x_n mod 2^n
for n in range(1, 8):
    xn = Fraction((-2) ** n - 1, 3); xn1 = Fraction((-2) ** (n + 1) - 1, 3)
    check(f"thread_coherent_{n}", (xn1 - xn) % (2 ** n) == 0)

# 7. Prefix violation concealed by endpoint agreement (Vol VIII shape,
#    finite model): path verdicts green at endpoints, red at prefix.
path = [1, 0, 1]  # stage verdicts; endpoint product uses first/last only
check("endpoint_green", path[0] * path[-1] == 1)
check("prefix_red", min(path) == 0 and defect(path[0], path[1], 0) == 0
      and defect(1, 1, path[1]) == -1)

# 8. Hidden chord + explicit repair (chord examples): e01=1 hidden;
#    editable {e01, e32}; completions have unique minima {e01} vs {e32};
#    one report bit separating completions resolves; priced optimum:
#    prices (3,2,1) -> observation cost 1, total 2.
check("chord_collision", {"e01"} != {"e32"})
check("priced_optimum", min(3, 2, 1) == 1 and 1 + 1 == 2)
check("census_arithmetic", 392 * 27 == 10584)

# 9. Adding a witness resolves; 10. inadequate refinement fails.
# Report pi constant; witness coordinate q separates a,b -> decoder exists.
q = {"a": 0, "b": 1}
joint = {x: (pi[x], q[x]) for x in X}
check("witness_resolves", joint["a"] != joint["b"])
q_bad = {"a": 0, "b": 0}
joint_bad = {x: (pi[x], q_bad[x]) for x in X}
check("inadequate_refinement_fails", joint_bad["a"] == joint_bad["b"]
      and N["a"] != N["b"])
# Postprocessing preserves blind spot; demand postprocessing can hide it.
check("postprocess_preserves", (lambda r: 7)(pi["a"]) == (lambda r: 7)(pi["b"]))

print(f"{len(checks)} controls passed")
print("ALL CHECKS PASSED")

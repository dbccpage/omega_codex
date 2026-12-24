# DER-9166 · Exact negative mass of a triangle

## Supplied inputs and claim boundary

Supply three binary variables A,B,C, uniform single marginals, an integer d>0 and disagreement probabilities p/d, q/d, r/d for AB, AC, BC with 0≤p,q,r≤d, as in [DER-9160](../noisy_triangle_marginals/README.md). A signed joint is any normalized real weighting of the eight assignments that reproduces the three pair tables. Its negative mass N is the sum of the absolute values of its negative entries. Neither a positive joint nor the optimality of a chosen reconstruction is assumed.

## Result

The minimum of N over all signed joints is

N_min = max(0, p+q+r-2d, p-q-r, q-p-r, r-p-q) / (2d).

At (p,q,r,d)=(3,3,3,4) it is 1/8.

## Derivation

Split the eight assignments into four antipodal pairs: all equal, C differs, B differs, A differs. For every assignment the indicator of each pair class is an affine combination of the constant and the three disagreement indicators, for example 1[a=b=c] = (1[a=b]+1[a=c]+1[b=c]-1)/2. So every signed joint with the reports gives the classes the masses

m0=(2d-p-q-r)/(2d), m1=(q+r-p)/(2d), m2=(p+r-q)/(2d), m3=(p+q-r)/(2d).

Since u⁻+v⁻ ≥ (u+v)⁻, the negative mass is at least the sum of the negative parts of these four masses. Splitting each class mass equally between its two assignments attains this bound. Flip symmetry then makes the singles uniform, and each pair table is the stated one. Any two class masses sum to a nonnegative number (for example m0+m1=1-p/d and m1+m2=r/d), so on 0≤p,q,r≤d at most one is negative and the sum is the displayed maximum.

The lower bound uses only the total and the three disagreement counts; uniform singles are attained, not assumed. N_min=0 exactly on DER-9160's criterion. Equality in a triangle inequality or the perimeter bound gives a zero class, still N=0. The largest value is 1/2, at (d,d,d) and at (d,0,0) and its permutations. The signed joints form the line base+τ·abc. The minimizers are exactly the τ with |τ| at most four times the smallest absolute class mass. At (3,3,3,4) the masses are (-1/8,3/8,3/8,3/8); the τ=0 minimizer has entries -1/16 twice and 3/16 six times.

## Exact Lean and Rust correspondence

[Atlas claim](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9166) · [DAG DER-9166](../../../derivation_dag.json) · [Lean module](../../../../fm/lean/Math/WitnessedDifference/TriangleNegativeMass.lean) · [Lean receipt](evidence/lean.json) · [Rust check](../../../../code/rust/checks/checks_g09/tests/test_triangle_negative_mass.rs).

The Lean statements use DER-9160's integer units: weights at total 4d, mismatch counts 4p, 4q, 4r, and `bound d p q r` = 2·(sum of the negative parts of the four class numerators).

| Lean theorem | Exact scope |
| --- | --- |
| `class_counts` | the four class masses from the total and mismatch counts, any signed weights |
| `class_lower_bound` | the negative mass dominates the negative parts of the class masses |
| `canonical_full_reports`, `canonical_cost` | the equal split has the full reports and costs `bound` |
| `lower_bound` | `bound ≤ cost ws` from the total and the three mismatch counts alone |
| `triangle_negative_mass_minimum` | attained, and every weight list with the reports costs at least `bound`; all integers |
| `bound_closed_form` | on 0≤p,q,r≤d: `bound = 2·max(0, p+q+r-2d, p-q-r, q-p-r, r-p-q)` |
| `bound_zero_iff` | `bound = 0` iff DER-9160's four inequalities |
| `three_quarters_triangle` | `bound 4 3 3 3 = 2` at total 16, so 1/8 |

All nine theorems use no axioms beyond `propext` and `Quot.sound`. Weights are integers at total 4d; a rational signed joint is covered after multiplying d, p, q, r by a common positive denominator, since the bound scales with them. The Rust target is an independent optimization. It checks that the eight-cell constraint system has rank seven with kernel abc, so the signed joints are one line. The negative mass is convex and piecewise linear on that line with integer breakpoints at scale 8d. Minimizing at the breakpoints on all 4,355 instances with d≤10 reproduces the formula, and the zero set is exactly DER-9160's criterion. The (3,3,3,4) control checks the entries, a second minimizer and a non-minimizing point.

# DER-11040. Gauges that add up over disjoint supports

## §1. Why this node exists

TFQ-0357 says that extensivity across disjoint replicas isolates L1 as "the unique norm" with
disjoint additivity and degree-1 homogeneity. Its Lean file (`WdpBatch5`) checks three things on a
two-entry carrier: L1 has both properties, the sum of squares lacks homogeneity, and the Euclidean
norm lacks disjoint additivity. It holds no uniqueness statement.

This node states what the two properties give. TFQ-0357 is left as it is.

## §2. Statement

Vectors are integer sequences that vanish from some index on. A gauge `f` sends a vector to an
integer.

- **Disjoint additive.** `f (x + y) = f x + f y` whenever at every index one of `x`, `y` is zero.
- **Axis homogeneous.** `f (c · e_k) = |c| · f (e_k)` for every axis `k` and integer `c`.

Checked in `fm/lean/Math/WitnessedDifference/DisjointAdditiveGauge.lean` (core only, no imports, axioms
within propext and Quot.sound, 17 theorems):

| Theorem | Content |
| --- | --- |
| `disjoint_additive_is_weighted_l1` | a gauge with both properties is a weighted L1: `f x` is the sum of `\|x i\| · f (e_i)` |
| `symmetric_is_multiple_of_l1` | if every unit vector has the same gauge `w`, then `f x = w · ‖x‖₁` |
| `normalised_symmetric_is_l1` | if that common value is 1, `f` is the unweighted L1 |
| `weighted_has_both_properties` | the gauge `\|x 0\| + 2 \|x 1\|` has both properties |
| `weighted_is_not_l1`, `two_properties_do_not_force_l1` | it gives 2 on the unit vector of axis 1, where L1 gives 1 |

So the two properties single out the weighted L1 gauges, one for each choice of weights. They
single out the unweighted L1 only together with two more conditions: the unit vectors all have
the same gauge, and that gauge is 1.

## §3. Derivation

A disjoint-additive gauge vanishes at zero, since zero is disjoint from itself. Cut `x` off at
index `k`. The cut at `k + 1` is the cut at `k` plus the single entry `x k` on axis `k`, and those
two have disjoint supports. Additivity splits the gauge, and axis homogeneity turns the single
entry into `|x k| · f (e_k)`. Induction on `k` gives the sum.

Positivity and the triangle inequality are not used, so the statement holds for gauges that are
not norms. Negative weights are allowed by the hypotheses.

## §4. Rust check

`code/rust/math/information_theory/information/disjoint_additive_gauge.rs` decides the two properties on a box
of vectors. `code/rust/checks/checks_g07/tests/test_disjoint_additive_gauge.rs` (4 tests), on
vectors of length 2 and 3 with entries in `-3..=3`:

| Gauge | Disjoint additive | Axis homogeneous | Equals its own weighted L1 |
| --- | --- | --- | --- |
| L1 | yes | yes | yes |
| weights 1, 2, 5 | yes | yes | yes |
| sum of squares | yes | no | no |
| largest absolute entry | no | yes | no |
| absolute value of the sum | no | yes | no |

`code/rust/checks/checks_g09/tests/test_disjoint_additive_gauge_mutations.rs` holds seven
statement mutations of the Lean module that fail to compile.

## §5. What is not carried

- **Rational or real vectors.** The statement is over integers. Over the reals, axis homogeneity
  for every real scalar is the same hypothesis and the same induction applies; it is not stated.
- **Infinite support.** Only vectors that vanish from some index on.
- **Any reason to prefer equal weights.** Why the unit vectors should have one gauge is a
  separate supplied condition (a symmetry of the carrier), not a consequence.
- **A change to TFQ-0357.** Its statement still says "unique norm". A wording that matches this
  node would be: "the gauges with both properties are the weighted L1 gauges; the unweighted L1
  is the one whose unit vectors all have gauge 1". That edit is proposed and not made here.

No minimum is claimed.

## §6. Provenance

New statements, from the Omega Engine synthesis of 2026-11-16 (document 02, section 3, paragraph
"What L1 means here"). Nothing is copied from a legacy repository. The fact is elementary. No
search of the literature was made and no novelty is claimed.

Admissions: `S0_lean_core_host`.

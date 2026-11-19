FAMILY: relativity
# Stage 7 Problem 1 (DER-14700): Rational 1+1 cone-keeping linear maps and interval calibration price retiring OWE-10600 as NEEDED

Freeze this text as `claim_v1` for Stage 7 Problem 1 (`DER-14700` on `B-PHYS`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 7 tests `lorentzian_interval_terms` (`OWE-10600` on `B-PHYS`) over the constructive rationals `Q`: what part of the 1+1 squared interval `squaredInterval t x = t^2 - x^2` and linear boost law (`DER-12600`, `DER-12601`) follows once linearity, quadraticity, and unit-clock calibration are supplied, and which explicit countermodels refute deriving `squaredInterval` from causal-cone order alone:

1. **Rational 1+1 linear maps keeping null rays:**
   - Define `lin2 (a b c d t x : Q) : Q x Q := (a * t + b * x, c * t + d * x)`.
   - Define null-cone vanishing `NullCone (t x : Q) : Prop := squaredInterval t x = 0` (`x^2 = t^2`).
2. **Conditional quadratic interval recovery:**
   - Define general binary quadratic forms `quad11 (A B C t x : Q) : Q := A * t * t + 2 * B * t * x + C * x * x`.
3. **Two independent cone-only countermodels (`OWE-10600` necessity):**
   - Conformal dilation `dilate 2` (`(t, x) |-> (2 * t, 2 * x)`) keeping `FutureCausal` iff-wise while scaling `squaredInterval` by `4`.
   - Quartic readout `quarticConeReadout (t x : Q) : Q := t * t * t * t - x * x * x * x` sharing the exact future-cone sign trichotomy and null locus with `squaredInterval`, while failing invariance under the normalized rational boost `(a, b) = (5/3, 4/3)` at `(1, 0)`.

## Claim REL1

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Classification of null-keeping 1+1 rational linear maps:** Establish `null_ray_pair_linear_iff` showing that `lin2 a b c d` carries the null ray pair `{(1, 1), (1, -1)}` to the two null rays (`((c + d = a + b /\ c - d = -(a - b)) \/ (c + d = -(a + b) /\ c - d = a - b))`) iff `(d = a /\ c = b) \/ (d = -a /\ c = -b)` (co-oriented boost-dilation vs spatially flipped boost-dilation), `null_keeping_linear_iff` showing that iff-wise null-cone keeping (`forall t x, NullCone (lin2 a b c d t x).1 (lin2 a b c d t x).2 <-> NullCone t x`) holds iff `a * a != b * b /\ ((d = a /\ c = b) \/ (d = -a /\ c = -b))` (eliminating rank-1 null collapses `c = a, d = b` and `c = -a, d = -b` via `(1, 0)`), and `interval_lin2_null_keeping` showing that `(d = a /\ c = b) \/ (d = -a /\ c = -b)` implies `squaredInterval (lin2 a b c d t x).1 (lin2 a b c d t x).2 = (a * a - b * b) * squaredInterval t x` for all `t, x : Q`, keeping `FutureCausal` iff-wise whenever `0 < a` and `b * b < a * a`.
2. **Conditional quadratic interval calibration:** Establish `quad11_null_iff` showing `quad11 A B C 1 1 = 0 /\ quad11 A B C 1 (-1) = 0 <-> B = 0 /\ C = -A`, and `quad11_unique_calibrated` showing that adding unit-clock normalization `quad11 A B C 1 0 = 1` uniquely yields `quad11 A B C t x = squaredInterval t x` for all `t, x : Q`.
3. **Refutation of cone-only interval determination (`OWE-10600` -> `NEEDED DER-14700`):** Establish both (i) `dilate_two_cone_countermodel` (`(forall t x, FutureCausal (dilate 2 t x).1 (dilate 2 t x).2 <-> FutureCausal t x) /\ squaredInterval (dilate 2 1 0).1 (dilate 2 1 0).2 = 4 /\ squaredInterval 1 0 = 1`) and (ii) `quarticConeReadout_same_future_cone` (`(0 <= t /\ 0 <= quarticConeReadout t x) <-> FutureCausal t x` and `quarticConeReadout t x = 0 <-> squaredInterval t x = 0`) alongside `quarticConeReadout_not_boost_invariant` (`Normalized (5/3) (4/3)` holds and `quarticConeReadout 1 0 = 1`, whereas `quarticConeReadout (boost (5/3) (4/3) 1 0).1 (boost (5/3) (4/3) 1 0).2 = 369 / 81 != 1`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), run the exact `6,561`-matrix census over integer 2x2 matrices `[[a, b], [c, d]]` with entries in `{-4..=4}` (`9^4 = 6,561`), counting all null-keeping matrices (`d = a, c = b` or `d = -a, c = -b`), future-cone-keeping matrices (`a > |b|`), interval-preserving Lorentz/flip matrices (`a^2 - b^2 = 1`, i.e., `(+-1, 0)` in integers plus rational Pythagorean boosts `(5/3, 4/3)` and `(5/4, 3/4)`), and checking both `dilate 2` scaling and the `369/81 != 1` quartic boost discrepancy on bounded rational grids.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.

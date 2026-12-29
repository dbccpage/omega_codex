import WitnessedDifference.RelativePhaseWitness

/-!
# Relative holonomy of three parallel edges: minimum repair cost and intensity both factor through it, and the cost does not carry the intensity

Source: new statements, written for the second slice of the research package
"Three action principles, one witness?" (2026-11-11). The slice was proposed in the
response to the adversarial review of `RelativePhaseWitness` and agreed on 2026-11-11.
Nothing is copied from a legacy repository. The statements are built on existing
declarations of this repository: `RelativePhaseWitness.threeEdgeCost`, `sixthRoot`,
`intensity3`, `quad`, `relCos`, `relSin`, `interference_law`, `quadrature_law`,
`two_cycle_hol`; `ProposalAdmissionBridge.FactorsOnImage`, `ReportImage`, `imageReport`,
`equal_report_opposite_decision_no_decoder`; `PhaseMultiplicity.weights`, `mix`;
`CycleL1Minimum.hol`, `pot`; `Obstruction.qabs`.

Layer: the factorisation statements, the missing decoder, the table and the readout
identities are formal distinctions. The minimum statements are a structural obstruction
over a stated comparison class. Nothing here is an operational specification or a
performed witnessing, and nothing is a statement about a physical system, a continuum
equation or an experiment. The quotient cost is not called an action.

What the module adds to `RelativePhaseWitness`. That module states cost bounds and
intensities for two phase triples and constructs no common space. Here the common space
is constructed for three parallel edges with phases in sixths of a turn: the pair of
differences to the first phase, modulo a whole turn (`relHol6`). The minimum repair cost
and the intensity are both functions of it, and the intensity is not a function of the
minimum cost.

Content.

The lift-by-lift reading.
* `fixed_lift_minima_differ`: with the first phase lifted by one turn the labels of the
  triples `(0, 0, 2)` and `(0, 1, 2)` are `(6, 0, 2)` and `(6, 1, 2)`, and the minima
  over the repair `a` alone are `6` and `5`. So the equal minimum `2` of
  `RelativePhaseWitness.equal_cost_different_intensity` is an equality of minima over
  lifts and repairs together, and not lift by lift.

Minimum repair cost, every order `N`. Three parallel edges with integer phases; a lift
adds an integer multiple of `N` to an edge; a repair is one integer `a`.
* `largestGap N d1 d2`: the largest of the three cyclic gaps of the points `0`, `d1`,
  `d2` on a cycle of length `N`, for `0 ≤ d1, d2 < N`. `gapCostN N d1 d2` is `N` minus
  that gap.
* `mul_trichotomy`: a multiple of a positive `N` is `0`, or at least `N`, or at most
  `-N`. This is the only fact about multiples the proofs use.
* `gapCostN_lower`: for phases `(0, d1, d2)` and `N > 0`, every repair of every lift
  costs at least `gapCostN N d1 d2`. The bound needs no range for `d1`, `d2`.
* `gapCostN_attained`: for `0 ≤ d1, d2 < N` that value is attained. Each of the four
  range bounds is needed here.
* `cost_shift`: a common shift of the three phases, and whole multiples of `N` in the
  two differences, move into the repair and the lifts.
* `min_cost_is_gapCostN`: for every `N > 0` and every integer phase triple, the minimum
  over all lifts and repairs exists and equals `gapCostN` of the two differences modulo
  `N`.
* `gapCostN_nonneg`: for `0 ≤ d1, d2 < N` the value is not negative, because it is
  attained by a sum of absolute values. Outside that range it can be negative
  (`gapCostN 6 7 7 = -1`), which is why the order 6 class functions take a typed carrier.

The common space at order 6.
* `RelativeHolonomy6 := Fin 6 × Fin 6`: the carrier of the classes. The bound below `6`
  is part of the type, so `hCost` and `hIntensity` accept no pair outside the 36 classes.
* `relHol6 k`: the two differences `k2 - k1`, `k3 - k1` modulo `6`, in the carrier.
* `relHol6_cast`, `relHol6_is_cycle_holonomy_mod_six`: its components are the holonomies
  (existing `hol`) of the two 2-cycles formed by edge 2 against edge 1 and edge 3 against
  edge 1, reduced modulo `6`.
* `relHol6_image`: every class `h` of the carrier is `relHol6` of its representative
  `(0, h.1, h.2)`; with the bound in the type, the image of `relHol6` is exactly the `36`
  pairs with both entries below `6`.
* `relHol6_eq_iff`: two triples have the same relative holonomy exactly when they differ
  by one common shift of the three phases and whole turns on single edges. So the
  projection discards that and nothing else.
* `hCost`, `hIntensity`: the cost `gapCostN 6` and the intensity of the representative
  `(0, d1, d2)` of a class. `hCost_nonneg`: the cost of every class is at least `0`.
* `min_cost_is_hCost_of_relHol6`, `min_cost_factors_through_relHol6`: the minimum repair
  cost of a triple, over all lifts and repairs, is `hCost` of its relative holonomy; so
  there is a function on the image of `relHol6` that returns the minimum.
* `intensity_is_hIntensity_of_relHol6`, `intensity_factors_through_relHol6`: the
  intensity is `hIntensity` of the relative holonomy. Support: `sixthRoot_mod`,
  `intensity3_residues`, `relHol6_residues`, and the phase-shift invariance below.
  `intensity_on_residues` (the `216` residue triples) is now a corollary; no case is
  evaluated.

Phase-shift invariance of the intensity.
* `eNorm_mul`: the Eisenstein norm is multiplicative, `N(z w) = N(z) N(w)`.
* `eMul_assoc`, `eMul_eAdd`: multiplication is associative and distributes over the sum.
* `sixthRoot_succ`, `sixthRoot_add`: adding `s` sixths of a turn multiplies by
  `sixthRoot s`, for every index (from the table of `RelativePhaseWitness.sixthRoot_table`
  and induction, not from a product table).
* `sixthRoot_norm`, `eNorm_unit_mul`: every sixth root has norm `1`, and multiplication by
  an element of norm `1` keeps the norm.
* `intensity3_shift`: `I(k1 + s, k2 + s, k3 + s) = I(k1, k2, k3)`. The shifted sum is
  `sixthRoot s` times the sum. The argument uses only that the common factor has norm `1`
  and that the norm is multiplicative; the six roots enter through their table and norms.
* `intensity_does_not_factor_through_min_cost`, `hIntensity_does_not_factor_through_hCost`:
  no decoder from the minimum cost to the intensity, on triples and on classes (data:
  the triples `(0, 0, 2)`, `(0, 1, 2)`; the classes `(0, 2)`, `(1, 2)`).
* `cost_intensity_table_on_classes`, `cost_intensity_table_order6`: every triple lies in
  one row of the table cost `0, 1, 2, 3, 4` against intensity `9, 7, 3 or 4, 1, 0`. So
  at order 6 the minimum cost loses exactly the distinction between the intensities `3`
  and `4`.
* `min_cost_factors_through_intensity_order6`: at order 6 the minimum cost is a function
  of the intensity (`costOfIntensity6`). This is a fact about order 6. The finite check
  finds the same for every order below `24` and a failure at order `24`; the failure at
  order 24 is stated below for one named pair.

Order 24 (added 2026-11-11 after the review of #49).
* `Cyc24`, `root24`: the carrier `Z[x]/(x^8 - x^4 + 1)` with the class of `x` as the chosen
  primitive 24th root. `root24_order`: that class has order exactly 24.
* `intensity24 k`: `∑_{i,j} x^(k_i - k_j)` in the carrier. `intensity24_order6`: on the
  representatives `(0, 4 d1, 4 d2)` it is the integer `hIntensity (d1, d2)`, so the new
  carrier computes the same observable as the order 6 carrier.
* `minCost24`, `minCost24_is_min`: the minimum repair cost at order 24, an instance of
  `min_cost_is_gapCostN`.
* `intensity24_pair`, `minCost24_pair`: `(0, 0, 8)` and `(0, 3, 9)` have intensity 3
  both and minimum costs 8 and 9.
* `min_cost_does_not_factor_through_intensity_order24`: at order 24 the minimum cost is not
  a function of the intensity. With `intensity_does_not_factor_through_min_cost`, neither
  functional determines the other in general; the order 6 converse is a fact of order 6.

Readouts of Gaussian-integer pairs.
* `three_readouts_decode_relative_phase_exact`: a decoder from `(weights, mix, quad)` to
  `(relCos, relSin)` exists. It halves an even integer.
* `relative_data_norm`: `relCos^2 + relSin^2 = w1 * w2`.
* `readout_coherence`: `(mix - w1 - w2)^2 + (w1 + w2 - quad)^2 = 4 * w1 * w2` for every
  pair.
* `readout_tuple_refused`: no pair has weights `(1, 1)`, `mix = 2` and `quad = 3`. The
  identity is a necessary condition on a tuple of readouts. It is not shown to be
  sufficient, and it is not: `(3, 3, 12, 6)` satisfies it and `3` is not a norm of a
  Gaussian integer (finite check, not a theorem here).

Task, comparison class and cost measure of the minimum statements. Task: minimise the sum
of the absolute residuals of three parallel edges over the admitted repairs and lifts.
The residuals all reach zero only when the three phases are equal modulo `N`; otherwise
the minimum is positive. Comparison class: every `Int` potential difference `a` and every
lift of each phase by an integer multiple of `N` (`N = 6` in the order 6 statements).
Cost measure: the unweighted sum of the absolute residuals.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `S5_additive_cost_target`: the cost measure is the additive sum of absolute residuals.
* Chosen carriers and readouts: those of `RelativePhaseWitness` (Eisenstein integers for
  sixth roots of unity, `GaussianInt` pairs, `weights`, `mix`, `quad`), and
  `Z[x]/(x^8 - x^4 + 1)` for 24th roots. That this polynomial is the 24th cyclotomic
  polynomial is not proved here; `root24_order` shows only that `x` has order 24 in it.
* Chosen representative of a class: `(0, d1, d2)`.
* Supplied data: the triples `(0, 0, 2)`, `(0, 1, 2)`, `(0, 0, 8)`, `(0, 3, 9)`; the lifted labels `(6, 0, 2)`,
  `(6, 1, 2)`; the tuple `(1, 1, 2, 3)`. They are given, not derived.
* Imported reading, not derived here: that amplitudes of alternatives add and that a
  readout is a squared modulus.

Not carried: the intensity at orders other than `6` and `24` (the cost side is for every
order; the intensity factorisation statements are at order 6 only, and at order 24 only
the named pair is stated); the comparison of cost and intensity for every order; a map between `GaussianInt` pairs and integer claims on
two paths; that rational or real potentials do no better than `Int` potentials; the
converse of the coherence identity; graphs other than three parallel edges; any
statement about a continuum or a relational variety functional.
-/

namespace WitnessedDifference.RelativeHolonomyBridge

open WitnessedDifference.ProposalAdmissionBridge
open WitnessedDifference.GaussianIntQuantumReadout
open WitnessedDifference.PhaseMultiplicity
open WitnessedDifference.Obstruction
open WitnessedDifference.CycleL1Minimum
open WitnessedDifference.RelativePhaseWitness

/-! ## The lift-by-lift reading of `equal_cost_different_intensity` is false -/

/-- With the first phase lifted by one turn, the minima over the repair alone are `6` for
the triple `(0, 0, 2)` and `5` for the triple `(0, 1, 2)`. -/
theorem fixed_lift_minima_differ :
    (∀ a : Int, 6 ≤ threeEdgeCost (0 + 6 * 1) (0 + 6 * 0) (2 + 6 * 0) a) ∧
    threeEdgeCost (0 + 6 * 1) (0 + 6 * 0) (2 + 6 * 0) 2 = 6 ∧
    (∀ a : Int, 5 ≤ threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) a) ∧
    threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) 2 = 5 := by
  refine ⟨?_, by decide, ?_, by decide⟩ <;>
  · intro a
    unfold threeEdgeCost qabs
    split <;> split <;> split <;> omega

/-! ## Minimum repair cost of three parallel edges, every order -/

/-- A multiple of a positive integer `N` is `0`, or at least `N`, or at most `-N`. -/
theorem mul_trichotomy (N m : Int) (hN : 0 < N) : N * m = 0 ∨ N ≤ N * m ∨ N * m ≤ -N := by
  rcases Int.lt_trichotomy m 0 with h | h | h
  · right; right
    have h1 : m ≤ -1 := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hN)
    rw [Int.mul_neg, Int.mul_one] at h2
    exact h2
  · left
    rw [h, Int.mul_zero]
  · right; left
    have h1 : 1 ≤ m := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hN)
    rw [Int.mul_one] at h2
    exact h2

/-- Largest cyclic gap of the points `0`, `d1`, `d2` on a cycle of length `N`, for
`0 ≤ d1, d2 < N`: the gaps are `min d1 d2`, `max d1 d2 - min d1 d2` and `N - max d1 d2`. -/
def largestGap (N d1 d2 : Int) : Int :=
  max (max (min d1 d2) (max d1 d2 - min d1 d2)) (N - max d1 d2)

/-- `N` minus the largest cyclic gap. -/
def gapCostN (N d1 d2 : Int) : Int := N - largestGap N d1 d2

/-- Phases `(0, d1, d2)` in `N`-ths of a turn: every repair of every lift costs at least
`gapCostN N d1 d2`. No range is assumed for `d1` and `d2`: outside `0 ≤ d1, d2 < N` the
value is still a lower bound, and it need not be attained there. -/
theorem gapCostN_lower (N d1 d2 n1 n2 n3 a : Int) (hN : 0 < N) :
    gapCostN N d1 d2 ≤ threeEdgeCost (0 + N * n1) (d1 + N * n2) (d2 + N * n3) a := by
  have t21 := mul_trichotomy N (n2 - n1) hN
  have t31 := mul_trichotomy N (n3 - n1) hN
  have t32 := mul_trichotomy N (n3 - n2) hN
  rw [Int.mul_sub] at t21 t31 t32
  unfold gapCostN largestGap threeEdgeCost qabs
  generalize N * n1 = P1 at *
  generalize N * n2 = P2 at *
  generalize N * n3 = P3 at *
  split <;> split <;> split <;> omega

/-- Phases `(0, d1, d2)` in `N`-ths of a turn: some lift and repair cost exactly `N` minus
the largest cyclic gap. -/
theorem gapCostN_attained (N d1 d2 : Int)
    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) :
    ∃ n1 n2 n3 a : Int,
      threeEdgeCost (0 + N * n1) (d1 + N * n2) (d2 + N * n3) a = gapCostN N d1 d2 := by
  unfold gapCostN largestGap threeEdgeCost qabs
  by_cases h12 : d1 ≤ d2
  · by_cases hAB : d2 ≤ N - d1
    · by_cases hAC : d2 ≤ N - d2 + d1
      · refine ⟨0, 0, 0, d1, ?_⟩
        simp only [Int.mul_zero]
        split <;> split <;> split <;> omega
      · refine ⟨1, 1, 0, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
    · by_cases hBC : N - d1 ≤ N - d2 + d1
      · refine ⟨1, 0, 0, d2, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
      · refine ⟨1, 1, 0, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
  · by_cases hAB : d1 ≤ N - d2
    · by_cases hAC : d1 ≤ N - d1 + d2
      · refine ⟨0, 0, 0, d2, ?_⟩
        simp only [Int.mul_zero]
        split <;> split <;> split <;> omega
      · refine ⟨1, 0, 1, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
    · by_cases hBC : N - d2 ≤ N - d1 + d2
      · refine ⟨1, 0, 0, d1, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
      · refine ⟨1, 0, 1, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega

/-- A common shift of the three phases, and whole multiples of `N` in the two differences,
move into the repair and the lifts. -/
theorem cost_shift (N k1 k2 k3 n1 n2 n3 a : Int) :
    threeEdgeCost (k1 + N * n1) (k2 + N * n2) (k3 + N * n3) a =
      threeEdgeCost (0 + N * n1) ((k2 - k1) % N + N * (n2 + (k2 - k1) / N))
        ((k3 - k1) % N + N * (n3 + (k3 - k1) / N)) (a - k1) := by
  unfold threeEdgeCost
  have q2 := Int.emod_add_mul_ediv (k2 - k1) N
  have q3 := Int.emod_add_mul_ediv (k3 - k1) N
  rw [Int.mul_add N n2, Int.mul_add N n3]
  generalize (k2 - k1) % N = R2 at *
  generalize (k3 - k1) % N = R3 at *
  generalize N * ((k2 - k1) / N) = Q2 at *
  generalize N * ((k3 - k1) / N) = Q3 at *
  generalize N * n1 = P1
  generalize N * n2 = P2
  generalize N * n3 = P3
  have e1 : k1 + P1 - a = 0 + P1 - (a - k1) := by omega
  have e2 : k2 + P2 - a = R2 + (P2 + Q2) - (a - k1) := by omega
  have e3 : k3 + P3 - a = R3 + (P3 + Q3) - (a - k1) := by omega
  rw [e1, e2, e3]

/-- For every order `N > 0` and every integer phase triple, the minimum repair cost over
all lifts by multiples of `N` and all repairs is `N` minus the largest cyclic gap of the
two differences to the first phase, reduced modulo `N`: a lower bound for every lift and
repair, and attained. -/
theorem min_cost_is_gapCostN (N k1 k2 k3 : Int) (hN : 0 < N) :
    (∀ n1 n2 n3 a : Int,
        gapCostN N ((k2 - k1) % N) ((k3 - k1) % N) ≤
          threeEdgeCost (k1 + N * n1) (k2 + N * n2) (k3 + N * n3) a) ∧
    ∃ n1 n2 n3 a : Int,
        threeEdgeCost (k1 + N * n1) (k2 + N * n2) (k3 + N * n3) a =
          gapCostN N ((k2 - k1) % N) ((k3 - k1) % N) := by
  have hne : N ≠ 0 := by omega
  have b1l : 0 ≤ (k2 - k1) % N := Int.emod_nonneg _ hne
  have b1u : (k2 - k1) % N < N := Int.emod_lt_of_pos _ hN
  have b2l : 0 ≤ (k3 - k1) % N := Int.emod_nonneg _ hne
  have b2u : (k3 - k1) % N < N := Int.emod_lt_of_pos _ hN
  constructor
  · intro n1 n2 n3 a
    rw [cost_shift]
    exact gapCostN_lower N _ _ _ _ _ _ hN
  · obtain ⟨n1, n2, n3, a, h⟩ := gapCostN_attained N _ _ b1l b1u b2l b2u
    refine ⟨n1, n2 - (k2 - k1) / N, n3 - (k3 - k1) / N, a + k1, ?_⟩
    rw [cost_shift, Int.sub_add_cancel, Int.sub_add_cancel, Int.add_sub_cancel]
    exact h

/-- The minimum is never negative: for `0 ≤ d1, d2 < N`, `gapCostN N d1 d2` is attained by
a sum of absolute values. -/
theorem gapCostN_nonneg (N d1 d2 : Int)
    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) : 0 ≤ gapCostN N d1 d2 := by
  obtain ⟨n1, n2, n3, a, h⟩ := gapCostN_attained N d1 d2 h1 h1' h2 h2'
  rw [← h]
  unfold threeEdgeCost qabs
  split <;> split <;> split <;> omega

/-! ## The relative holonomy space at order 6 -/

/-- The carrier of relative holonomy classes at order 6: two residues modulo a whole turn.
The bound is in the type, so no pair outside the 36 classes can be passed to `hCost` or
`hIntensity`. A numeral at `Fin 6` is read modulo `6` by Lean's `OfNat` instance, so
`((7 : Fin 6), (7 : Fin 6))` names the class `(1, 1)`; a pair of naturals needs a proof of
both bounds to enter. -/
abbrev RelativeHolonomy6 := Fin 6 × Fin 6

/-- Relative holonomy of a phase triple in sixths of a turn: the differences of the second
and third phase to the first, modulo a whole turn. -/
def relHol6 (k : Nat × Nat × Nat) : RelativeHolonomy6 :=
  (⟨(k.2.1 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨(k.2.2 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩)

/-- The components of `relHol6` as integer differences modulo `6`. -/
theorem relHol6_cast (k : Nat × Nat × Nat) :
    ((relHol6 k).1.val : Int) = ((k.2.1 : Int) - k.1) % 6 ∧
    ((relHol6 k).2.val : Int) = ((k.2.2 : Int) - k.1) % 6 := by
  unfold relHol6
  constructor <;> simp only <;> omega

/-- The components of `relHol6` are the holonomies of the two 2-cycles formed by edge 2
against edge 1 and by edge 3 against edge 1, reduced modulo `6`. -/
theorem relHol6_is_cycle_holonomy_mod_six (k : Nat × Nat × Nat) :
    ((relHol6 k).1.val : Int) = hol 2 (pot [(k.2.1 : Int), -(k.1 : Int)]) % 6 ∧
    ((relHol6 k).2.val : Int) = hol 2 (pot [(k.2.2 : Int), -(k.1 : Int)]) % 6 := by
  rw [two_cycle_hol, two_cycle_hol]
  exact relHol6_cast k

/-- Every class of the carrier is the relative holonomy of a phase triple, namely of its
representative `(0, d1, d2)`. With the bound in the type this is the statement that the
image of `relHol6` is the 36 pairs with both entries below `6`. -/
theorem relHol6_image (h : RelativeHolonomy6) : relHol6 (0, h.1.val, h.2.val) = h := by
  obtain ⟨⟨d1, h1⟩, ⟨d2, h2⟩⟩ := h
  unfold relHol6
  apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega

/-- Two phase triples have the same relative holonomy exactly when they differ by one
common shift of the three phases and whole turns on single edges. -/
theorem relHol6_eq_iff (k k' : Nat × Nat × Nat) :
    relHol6 k = relHol6 k' ↔
      ∃ s : Int, ((k'.1 : Int) - k.1 - s) % 6 = 0 ∧ ((k'.2.1 : Int) - k.2.1 - s) % 6 = 0 ∧
        ((k'.2.2 : Int) - k.2.2 - s) % 6 = 0 := by
  obtain ⟨a1, a2⟩ := relHol6_cast k
  obtain ⟨b1, b2⟩ := relHol6_cast k'
  constructor
  · intro h
    rw [h] at a1 a2
    refine ⟨(k'.1 : Int) - k.1, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨s, h1, h2, h3⟩
    apply Prod.ext <;> apply Fin.ext <;> omega

/-- Minimum repair cost of a class: `6` minus the largest cyclic gap. -/
def hCost (h : RelativeHolonomy6) : Int := gapCostN 6 h.1.val h.2.val

/-- Intensity of the class representative `(0, d1, d2)`. -/
def hIntensity (h : RelativeHolonomy6) : Int := intensity3 (0, h.1.val, h.2.val)

/-- The minimum repair cost of a class is not negative. -/
theorem hCost_nonneg (h : RelativeHolonomy6) : 0 ≤ hCost h := by
  unfold hCost
  exact gapCostN_nonneg 6 _ _ (Int.natCast_nonneg _) (by have := h.1.isLt; omega)
    (Int.natCast_nonneg _) (by have := h.2.isLt; omega)

/-- The minimum repair cost of a phase triple, over every lift by whole turns and every
repair, is `hCost` of its relative holonomy: a lower bound for every lift and repair, and
attained. -/
theorem min_cost_is_hCost_of_relHol6 (k : Nat × Nat × Nat) :
    (∀ n1 n2 n3 a : Int,
        hCost (relHol6 k) ≤
          threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a) ∧
    ∃ n1 n2 n3 a : Int,
        threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a =
          hCost (relHol6 k) := by
  obtain ⟨hc1, hc2⟩ := relHol6_cast k
  unfold hCost
  rw [hc1, hc2]
  exact min_cost_is_gapCostN 6 k.1 k.2.1 k.2.2 (by decide)

/-- The minimum repair cost is a function of the relative holonomy: one function on the
image of `relHol6` returns, for every triple, a lower bound of every lift and repair that
is attained. -/
theorem min_cost_factors_through_relHol6 :
    ∃ F : ReportImage relHol6 → Int, ∀ k : Nat × Nat × Nat,
      (∀ n1 n2 n3 a : Int,
          F (imageReport relHol6 k) ≤
            threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a) ∧
      ∃ n1 n2 n3 a : Int,
          threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a =
            F (imageReport relHol6 k) :=
  ⟨fun r => hCost r.val, min_cost_is_hCost_of_relHol6⟩

/-- `sixthRoot` depends on its index modulo `6`. -/
theorem sixthRoot_mod (k : Nat) : sixthRoot (k % 6) = sixthRoot k := by
  unfold sixthRoot
  rw [Nat.mod_mod]

/-- The intensity depends on the three phases modulo `6`. -/
theorem intensity3_residues (k : Nat × Nat × Nat) :
    intensity3 (k.1 % 6, k.2.1 % 6, k.2.2 % 6) = intensity3 k := by
  unfold intensity3
  simp only [sixthRoot_mod]

/-! ## Phase-shift invariance of the intensity, from multiplicativity of the norm -/

/-- The Eisenstein norm is multiplicative: `N(z w) = N(z) N(w)`. -/
theorem eNorm_mul (z w : Eis) : eNorm (eMul z w) = eNorm z * eNorm w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [eNorm, eMul]
  simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

/-- Multiplication of Eisenstein integers is associative. -/
theorem eMul_assoc (x y z : Eis) : eMul (eMul x y) z = eMul x (eMul y z) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  obtain ⟨e, f⟩ := z
  simp only [eMul]
  apply Prod.ext
  · simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg,
      Int.mul_comm, Int.mul_left_comm]
    omega
  · simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg,
      Int.mul_comm, Int.mul_left_comm]
    omega

/-- Multiplication distributes over the sum. -/
theorem eMul_eAdd (u z w : Eis) : eMul u (eAdd z w) = eAdd (eMul u z) (eMul u w) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := z
  obtain ⟨e, f⟩ := w
  simp only [eMul, eAdd]
  apply Prod.ext <;> simp only [Int.mul_add] <;> omega

/-- One more sixth of a turn is multiplication by `sixthRoot 1`, for every index. -/
theorem sixthRoot_succ (k : Nat) : sixthRoot (k + 1) = eMul (sixthRoot 1) (sixthRoot k) := by
  have hk : k % 6 < 6 := Nat.mod_lt _ (by decide)
  have step := sixthRoot_table.2.1 (k % 6) hk
  have e : (k % 6 + 1) % 6 = (k + 1) % 6 := by omega
  rw [← sixthRoot_mod (k % 6 + 1), e, sixthRoot_mod, sixthRoot_mod] at step
  exact step

/-- Adding `s` sixths of a turn is multiplication by `sixthRoot s`. -/
theorem sixthRoot_add (k s : Nat) : sixthRoot (k + s) = eMul (sixthRoot s) (sixthRoot k) := by
  induction s with
  | zero =>
    obtain ⟨a, b⟩ := sixthRoot k
    show (a, b) = ((1 : Int) * a - 0 * b, 1 * b + 0 * a - 0 * b)
    apply Prod.ext <;> simp only <;> omega
  | succ s ih =>
    rw [← Nat.add_assoc, sixthRoot_succ, ih, ← eMul_assoc, ← sixthRoot_succ]

/-- Every sixth root has norm `1`. -/
theorem sixthRoot_norm (k : Nat) : eNorm (sixthRoot k) = 1 := by
  rw [← sixthRoot_mod]
  exact sixthRoot_table.2.2.2 (k % 6) (Nat.mod_lt _ (by decide))

/-- Multiplication by an element of norm `1` keeps the norm. -/
theorem eNorm_unit_mul (u z : Eis) (hu : eNorm u = 1) : eNorm (eMul u z) = eNorm z := by
  rw [eNorm_mul, hu, Int.one_mul]

/-- A common phase shift leaves the intensity unchanged:
`I(k1 + s, k2 + s, k3 + s) = I(k1, k2, k3)`. The sum of the shifted amplitudes is
`sixthRoot s` times the sum, and `sixthRoot s` has norm `1`. -/
theorem intensity3_shift (k : Nat × Nat × Nat) (s : Nat) :
    intensity3 (k.1 + s, k.2.1 + s, k.2.2 + s) = intensity3 k := by
  unfold intensity3
  simp only [sixthRoot_add _ s]
  rw [← eMul_eAdd, ← eMul_eAdd]
  exact eNorm_unit_mul _ _ (sixthRoot_norm s)

/-- `relHol6` depends on the three phases modulo `6`. -/
theorem relHol6_residues (k : Nat × Nat × Nat) :
    relHol6 (k.1 % 6, k.2.1 % 6, k.2.2 % 6) = relHol6 k := by
  unfold relHol6
  apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega

/-- The intensity of a phase triple is `hIntensity` of its relative holonomy. Proof: the
triple and the representative `(0, d1, d2)` of its class, shifted by `k1 mod 6`, agree
modulo `6`, and the shift does not change the intensity (`intensity3_shift`). -/
theorem intensity_is_hIntensity_of_relHol6 (k : Nat × Nat × Nat) :
    intensity3 k = hIntensity (relHol6 k) := by
  have e1 : (0 + k.1 % 6) % 6 = k.1 % 6 := by omega
  have e2 : ((relHol6 k).1.val + k.1 % 6) % 6 = k.2.1 % 6 := by
    unfold relHol6; simp only; omega
  have e3 : ((relHol6 k).2.val + k.1 % 6) % 6 = k.2.2 % 6 := by
    unfold relHol6; simp only; omega
  calc intensity3 k = intensity3 (k.1 % 6, k.2.1 % 6, k.2.2 % 6) := (intensity3_residues k).symm
    _ = intensity3 ((0 + k.1 % 6) % 6, ((relHol6 k).1.val + k.1 % 6) % 6,
          ((relHol6 k).2.val + k.1 % 6) % 6) := by rw [e1, e2, e3]
    _ = intensity3 (0 + k.1 % 6, (relHol6 k).1.val + k.1 % 6, (relHol6 k).2.val + k.1 % 6) :=
          intensity3_residues (0 + k.1 % 6, (relHol6 k).1.val + k.1 % 6,
            (relHol6 k).2.val + k.1 % 6)
    _ = hIntensity (relHol6 k) :=
          intensity3_shift (0, (relHol6 k).1.val, (relHol6 k).2.val) (k.1 % 6)

/-- On all `216` residue triples the intensity is `hIntensity` of the relative holonomy. A
corollary of `intensity_is_hIntensity_of_relHol6`; no case is evaluated. -/
theorem intensity_on_residues : ∀ r1 r2 r3 : Fin 6,
    intensity3 (r1.val, r2.val, r3.val) = hIntensity (relHol6 (r1.val, r2.val, r3.val)) :=
  fun r1 r2 r3 => intensity_is_hIntensity_of_relHol6 (r1.val, r2.val, r3.val)

/-- The intensity is a function of the relative holonomy. -/
theorem intensity_factors_through_relHol6 : FactorsOnImage relHol6 intensity3 :=
  ⟨fun r => hIntensity r.val, fun k => (intensity_is_hIntensity_of_relHol6 k).symm⟩

/-- The intensity is not a function of the minimum repair cost. -/
theorem intensity_does_not_factor_through_min_cost :
    ¬ FactorsOnImage (fun k => hCost (relHol6 k)) intensity3 :=
  equal_report_opposite_decision_no_decoder _ intensity3 (0, 0, 2) (0, 1, 2)
    (by decide) (by decide)

/-- The same on the classes: `hIntensity` is not a function of `hCost`. -/
theorem hIntensity_does_not_factor_through_hCost : ¬ FactorsOnImage hCost hIntensity :=
  equal_report_opposite_decision_no_decoder hCost hIntensity (0, 2) (1, 2)
    (by decide) (by decide)

set_option maxRecDepth 20000 in
/-- Every class lies in one row of the table of cost against intensity. -/
theorem cost_intensity_table_on_classes : ∀ d1 d2 : Fin 6,
    (hCost (d1, d2) = 0 ∧ hIntensity (d1, d2) = 9) ∨
    (hCost (d1, d2) = 1 ∧ hIntensity (d1, d2) = 7) ∨
    (hCost (d1, d2) = 2 ∧ (hIntensity (d1, d2) = 3 ∨ hIntensity (d1, d2) = 4)) ∨
    (hCost (d1, d2) = 3 ∧ hIntensity (d1, d2) = 1) ∨
    (hCost (d1, d2) = 4 ∧ hIntensity (d1, d2) = 0) := by
  decide

/-- Every phase triple lies in one row of the table: minimum cost `0, 1, 2, 3, 4` against
intensity `9, 7, 3 or 4, 1, 0`. The minimum cost fixes the intensity except at cost `2`. -/
theorem cost_intensity_table_order6 (k : Nat × Nat × Nat) :
    (hCost (relHol6 k) = 0 ∧ intensity3 k = 9) ∨
    (hCost (relHol6 k) = 1 ∧ intensity3 k = 7) ∨
    (hCost (relHol6 k) = 2 ∧ (intensity3 k = 3 ∨ intensity3 k = 4)) ∨
    (hCost (relHol6 k) = 3 ∧ intensity3 k = 1) ∨
    (hCost (relHol6 k) = 4 ∧ intensity3 k = 0) := by
  have h := cost_intensity_table_on_classes (relHol6 k).1 (relHol6 k).2
  rw [intensity_is_hIntensity_of_relHol6 k]
  exact h

/-- Table from intensity to minimum cost at order 6. -/
def costOfIntensity6 (i : Int) : Int :=
  if i = 9 then 0 else if i = 7 then 1 else if i = 4 then 2 else if i = 3 then 2
  else if i = 1 then 3 else 4

/-- At order 6 the minimum repair cost is a function of the intensity. -/
theorem min_cost_factors_through_intensity_order6 :
    FactorsOnImage intensity3 (fun k => hCost (relHol6 k)) := by
  refine ⟨fun r => costOfIntensity6 r.val, ?_⟩
  intro k
  show costOfIntensity6 (intensity3 k) = hCost (relHol6 k)
  rcases cost_intensity_table_order6 k with ⟨hc, hi⟩ | ⟨hc, hi⟩ | ⟨hc, hi | hi⟩ | ⟨hc, hi⟩ |
    ⟨hc, hi⟩ <;> rw [hc, hi] <;> rfl

/-! ## Order 24: the minimum cost is not a function of the intensity -/

/-- Elements `c0 + c1 x + ... + c7 x^7` of `Z[x]/(x^8 - x^4 + 1)`, the 24th cyclotomic
polynomial. The class of `x` is the chosen primitive 24th root of unity. -/
structure Cyc24 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
deriving DecidableEq

/-- Sum. -/
def cyc24Add (z w : Cyc24) : Cyc24 :=
  ⟨z.c0 + w.c0, z.c1 + w.c1, z.c2 + w.c2, z.c3 + w.c3, z.c4 + w.c4, z.c5 + w.c5,
   z.c6 + w.c6, z.c7 + w.c7⟩

/-- Multiplication by `x`, with `x^8 = x^4 - 1`. -/
def cyc24MulX (z : Cyc24) : Cyc24 :=
  ⟨-z.c7, z.c0, z.c1, z.c2, z.c3 + z.c7, z.c4, z.c5, z.c6⟩

/-- The integer `n` in the carrier. -/
def cyc24Const (n : Int) : Cyc24 := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩

/-- `x^k`. -/
def root24Pow : Nat → Cyc24
  | 0 => cyc24Const 1
  | k + 1 => cyc24MulX (root24Pow k)

/-- The root for a phase of `k` 24ths of a turn. -/
def root24 (k : Nat) : Cyc24 := root24Pow (k % 24)

/-- The class of `x` has order exactly `24`: `x^24 = 1` and no smaller positive power is
`1`. -/
theorem root24_order :
    root24Pow 24 = cyc24Const 1 ∧
    ∀ k : Fin 24, k.val ≠ 0 → root24Pow k.val ≠ cyc24Const 1 := by
  decide

/-- Intensity of three unit amplitudes with phases in 24ths of a turn, as the element
`∑_{i,j} x^(k_i - k_j)` of the carrier (`x^(-k)` is written `x^(24 - k mod 24)`). Under the
imported reading this is `|x^k1 + x^k2 + x^k3|^2`, with the conjugate of a root its
inverse. -/
def intensity24 (k : Nat × Nat × Nat) : Cyc24 :=
  let ks := [k.1, k.2.1, k.2.2]
  ks.foldr (fun i acc => ks.foldr (fun j acc' => cyc24Add (root24 (i + (24 - j % 24))) acc')
    acc) (cyc24Const 0)

set_option maxRecDepth 20000 in
/-- The carrier agrees with the order 6 intensity: `x^4` is a primitive sixth root, and on
the representatives `(0, 4 d1, 4 d2)` of the 36 classes `intensity24` is the integer
`hIntensity (d1, d2)`. -/
theorem intensity24_order6 : ∀ d1 d2 : Fin 6,
    intensity24 (0, 4 * d1.val, 4 * d2.val) = cyc24Const (hIntensity (d1, d2)) := by
  decide

/-- The triples `(0, 0, 8)` and `(0, 3, 9)` have the same intensity, the integer `3`. -/
theorem intensity24_pair :
    intensity24 (0, 0, 8) = cyc24Const 3 ∧ intensity24 (0, 3, 9) = cyc24Const 3 := by
  decide

/-- Minimum repair cost at order 24: `24` minus the largest cyclic gap of the differences. -/
def minCost24 (k : Nat × Nat × Nat) : Int :=
  gapCostN 24 (((k.2.1 : Int) - k.1) % 24) (((k.2.2 : Int) - k.1) % 24)

/-- `minCost24` is the minimum over every lift by whole turns and every repair. -/
theorem minCost24_is_min (k : Nat × Nat × Nat) :
    (∀ n1 n2 n3 a : Int,
        minCost24 k ≤ threeEdgeCost (k.1 + 24 * n1) (k.2.1 + 24 * n2) (k.2.2 + 24 * n3) a) ∧
    ∃ n1 n2 n3 a : Int,
        threeEdgeCost (k.1 + 24 * n1) (k.2.1 + 24 * n2) (k.2.2 + 24 * n3) a = minCost24 k :=
  min_cost_is_gapCostN 24 k.1 k.2.1 k.2.2 (by decide)

/-- The minimum costs of the two triples are `8` and `9`. -/
theorem minCost24_pair : minCost24 (0, 0, 8) = 8 ∧ minCost24 (0, 3, 9) = 9 := by
  decide

/-- At order 24 the minimum repair cost is not a function of the intensity. Compare
`min_cost_factors_through_intensity_order6`: at order 6 it is. -/
theorem min_cost_does_not_factor_through_intensity_order24 :
    ¬ FactorsOnImage intensity24 minCost24 :=
  equal_report_opposite_decision_no_decoder intensity24 minCost24 (0, 0, 8) (0, 3, 9)
    (intensity24_pair.1.trans intensity24_pair.2.symm) (by decide)

/-! ## Readouts of Gaussian-integer pairs: exact decoder and coherence identity -/

/-- Sector weights, `mix` and `quad` together decode both relative phase components. The
decoder halves an even integer. -/
theorem three_readouts_decode_relative_phase_exact :
    FactorsOnImage (fun p => (weights p, mix p, quad p)) (fun p => (relCos p, relSin p)) := by
  refine ⟨fun r => ((r.val.2.1 - r.val.1.1 - r.val.1.2) / 2,
    (r.val.1.1 + r.val.1.2 - r.val.2.2) / 2), ?_⟩
  intro p
  have h1 := interference_law p
  have h2 := quadrature_law p
  show (((mix p - (weights p).1 - (weights p).2) / 2,
         ((weights p).1 + (weights p).2 - quad p) / 2) : Int × Int) = (relCos p, relSin p)
  apply Prod.ext <;> simp only <;> omega

/-- `|conj z1 * z2|^2 = |z1|^2 * |z2|^2`. -/
theorem relative_data_norm (p : GaussianInt × GaussianInt) :
    relCos p * relCos p + relSin p * relSin p = (weights p).1 * (weights p).2 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [weights, relCos, relSin, gnorm, gmul, gconj]
  simp only [Int.mul_add, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

/-- Coherence identity of the three readouts:
`(mix - w1 - w2)^2 + (w1 + w2 - quad)^2 = 4 * w1 * w2`. -/
theorem readout_coherence (p : GaussianInt × GaussianInt) :
    (mix p - (weights p).1 - (weights p).2) * (mix p - (weights p).1 - (weights p).2) +
      ((weights p).1 + (weights p).2 - quad p) * ((weights p).1 + (weights p).2 - quad p) =
      4 * ((weights p).1 * (weights p).2) := by
  have h1 : mix p - (weights p).1 - (weights p).2 = 2 * relCos p := by
    have := interference_law p; omega
  have h2 : (weights p).1 + (weights p).2 - quad p = 2 * relSin p := by
    have := quadrature_law p; omega
  rw [h1, h2, ← relative_data_norm p]
  have e1 : 2 * relCos p * (2 * relCos p) = 4 * (relCos p * relCos p) := by
    rw [Int.mul_assoc, Int.mul_left_comm (relCos p) 2 (relCos p), ← Int.mul_assoc]; rfl
  have e2 : 2 * relSin p * (2 * relSin p) = 4 * (relSin p * relSin p) := by
    rw [Int.mul_assoc, Int.mul_left_comm (relSin p) 2 (relSin p), ← Int.mul_assoc]; rfl
  rw [e1, e2, Int.mul_add]

/-- No pair has sector weights `(1, 1)`, `mix = 2` and `quad = 3`: the coherence identity
refuses the tuple. -/
theorem readout_tuple_refused :
    ¬ ∃ p : GaussianInt × GaussianInt, weights p = (1, 1) ∧ mix p = 2 ∧ quad p = 3 := by
  rintro ⟨p, hw, hm, hq⟩
  have h := readout_coherence p
  rw [hw, hm, hq] at h
  exact absurd h (by decide)

end WitnessedDifference.RelativeHolonomyBridge

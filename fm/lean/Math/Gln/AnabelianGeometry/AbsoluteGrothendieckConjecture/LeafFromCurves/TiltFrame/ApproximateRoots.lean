import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open Polynomial

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]

theorem ac_sharp_zero (T : Tilt p K E) : T.sharp 0 = 0 := by
  rw [← norm_eq_zero, T.sharp_norm, norm_zero]

theorem ac_sharp_sum (T : Tilt p K E) {ι : Type} (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖T.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, T.sharp (f i)‖ ≤ (p : ℝ)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ac_sharp_zero, sub_self, norm_zero]
    positivity
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 : ‖∑ i ∈ s, f i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one hs
    have e : T.sharp (f a + ∑ i ∈ s, f i) - (T.sharp (f a) + ∑ i ∈ s, T.sharp (f i)) =
        (T.sharp (f a + ∑ i ∈ s, f i) - T.sharp (f a) - T.sharp (∑ i ∈ s, f i)) +
        (T.sharp (∑ i ∈ s, f i) - ∑ i ∈ s, T.sharp (f i)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (T.sharp_add _ _ h1 h2) (ih hs))

theorem ac_root_le {L : Type} [NormedField L] [IsUltrametricDist L] (d : ℕ) (c : ℕ → L)
    (hc : ∀ i : ℕ, ‖c i‖ ≤ 1) (y : L) (hd : d ≠ 0)
    (hy : y ^ d + ∑ i ∈ Finset.range d, c i * y ^ i = 0) : ‖y‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have h1 : ‖y ^ d‖ = ‖∑ i ∈ Finset.range d, c i * y ^ i‖ := by
    rw [eq_neg_of_add_eq_zero_left hy, norm_neg]
  have h2 : ‖∑ i ∈ Finset.range d, c i * y ^ i‖ ≤ ‖y‖ ^ (d - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    have hi' : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
    rw [norm_mul, norm_pow]
    calc ‖c i‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ (d - 1) :=
          mul_le_mul (hc i) (pow_le_pow_right₀ h.le hi') (by positivity) zero_le_one
      _ = _ := one_mul _
  rw [norm_pow] at h1
  have h3 : ‖y‖ ^ d ≤ ‖y‖ ^ (d - 1) := h1 ▸ h2
  have h4 := pow_lt_pow_right₀ h (Nat.sub_lt (Nat.pos_of_ne_zero hd) one_pos)
  linarith

end

end AbsoluteGrothendieck.TiltCurvesLeaf

import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries

noncomputable def firstVariableSubst (K : Type*) [CommRing K] (h : ℕ) : Fin (h + 1) → MvPowerSeries (Fin 1) K :=
  fun i => if i = 0 then X 0 else 0

theorem b_hasSubst (K : Type*) [CommRing K] (h : ℕ) : HasSubst (firstVariableSubst K h) :=
  hasSubst_of_constantCoeff_zero fun i => by unfold firstVariableSubst; split_ifs <;> simp

theorem prod_firstVariableSubst_pow {K : Type*} [CommRing K] {h : ℕ} (d : Fin (h + 1) →₀ ℕ) :
    (d.prod fun s k => firstVariableSubst K h s ^ k) =
      if d = Finsupp.single 0 (d 0) then (X 0 : MvPowerSeries (Fin 1) K) ^ (d 0) else 0 := by
  classical
  split_ifs with hd
  · conv_lhs => rw [hd]
    rw [Finsupp.prod_single_index (by simp)]
    simp [firstVariableSubst]
  · obtain ⟨s, hs, hs0⟩ : ∃ s, d s ≠ 0 ∧ s ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hd
      ext s
      by_cases h0 : s = 0
      · subst h0; simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm h0)]
        by_contra h1
        exact h0 (hc s h1)
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) (by simp [firstVariableSubst, hs0, zero_pow hs])

theorem coeff_rho {K : Type*} [CommRing K] {h : ℕ} (G : MvPowerSeries (Fin (h + 1)) K)
    (e : Fin 1 →₀ ℕ) : coeff e (subst (firstVariableSubst K h) G) = coeff (Finsupp.single 0 (e 0)) G := by
  classical
  have he : e = Finsupp.single 0 (e 0) := Finsupp.unique_single e
  rw [coeff_subst (b_hasSubst K h), finsum_eq_single _ (Finsupp.single 0 (e 0))]
  · rw [prod_firstVariableSubst_pow, if_pos (by simp), Finsupp.single_eq_same, X_pow_eq, coeff_monomial, if_pos he,
      smul_eq_mul, mul_one]
  · intro d hd
    rw [prod_firstVariableSubst_pow]
    split_ifs with h1
    · rw [X_pow_eq, coeff_monomial, if_neg, smul_zero]
      intro h2
      apply hd
      rw [h1]
      congr 1
      have := congrArg (fun x : Fin 1 →₀ ℕ => x 0) h2
      simpa using this.symm
    · simp

end AbsoluteGrothendieck.WeightTowerSplitting.Fact

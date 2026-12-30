import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightedGradedCompletion
open MvPowerSeries Finset.HasAntidiagonal

section Grade
variable {κ R : Type} [CommRing R] (w : κ → ℕ)

theorem weightedHomogeneousComponent_mul (m : ℕ) (F G : MvPowerSeries κ R) :
    weightedHomogeneousComponent w m (F * G) =
      ∑ q ∈ antidiagonal m, weightedHomogeneousComponent w q.1 F * weightedHomogeneousComponent w q.2 G := by
  classical
  ext β
  simp only [coeff_weightedHomogeneousComponent, MvPowerSeries.coeff_mul, map_sum]
  rw [Finset.sum_comm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    rw [Finset.sum_eq_single (Finsupp.weight w q.1, Finsupp.weight w q.2)]
    · simp
    · intro r _ hne
      by_cases h1 : Finsupp.weight w q.1 = r.1
      · by_cases h2 : Finsupp.weight w q.2 = r.2
        · exact absurd (Prod.ext h1.symm h2.symm) hne
        · simp [h2]
      · simp [h1]
    · intro hn
      exact absurd (mem_antidiagonal.2 (by rw [← h, ← hq, map_add])) hn
  · symm
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr => ?_
    rw [mem_antidiagonal] at hq hr
    by_cases h1 : Finsupp.weight w q.1 = r.1
    · by_cases h2 : Finsupp.weight w q.2 = r.2
      · exact absurd (by rw [← hq, map_add, h1, h2, hr]) h
      · simp [h2]
    · simp [h1]

theorem weightedHomogeneousComponent_one (m : ℕ) : weightedHomogeneousComponent w m (1 : MvPowerSeries κ R) = if m = 0 then 1 else 0 := by
  classical
  ext β
  rw [coeff_weightedHomogeneousComponent]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, coeff_one]
    by_cases hβ : β = 0
    · simp [hβ]
    · simp [hβ]
  · rw [if_neg hm, map_zero, coeff_one]
    by_cases hβ : β = 0
    · subst hβ; simp [Ne.symm hm]
    · simp [hβ]

def theta : MvPowerSeries κ R →+* PowerSeries (MvPowerSeries κ R) where
  toFun F := PowerSeries.mk fun m => weightedHomogeneousComponent w m F
  map_one' := by
    ext m : 1
    rw [PowerSeries.coeff_mk, weightedHomogeneousComponent_one, PowerSeries.coeff_one]
  map_mul' F G := by
    ext m : 1
    rw [PowerSeries.coeff_mk, weightedHomogeneousComponent_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  map_zero' := by ext m : 1; simp
  map_add' F G := by ext m : 1; simp

@[simp] theorem coeff_theta (m : ℕ) (F : MvPowerSeries κ R) :
    PowerSeries.coeff m (theta w F) = weightedHomogeneousComponent w m F := by
  simp only [theta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

end Grade

section Pow
variable {κ R : Type} [CommRing R] [Fintype κ]

theorem mem_span_X_pow (D : ℕ) (G : MvPowerSeries κ R) (hG : ∀ β : κ →₀ ℕ, Finsupp.degree β < D → coeff β G = 0) :
    G ∈ Ideal.span (Set.range (X : κ → MvPowerSeries κ R)) ^ D := by
  classical
  induction D generalizing G with
  | zero => simp
  | succ D ih =>
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · have : G = 0 := by
        ext β
        rw [Subsingleton.elim β 0, map_zero]
        exact hG 0 (by simp)
      rw [this]; exact zero_mem _
    · let c : (κ →₀ ℕ) → κ := fun β => if h : β.support.Nonempty then h.choose else Classical.arbitrary κ
      have hc (β : κ →₀ ℕ) (h : β ≠ 0) : c β ∈ β.support := by
        have h' : β.support.Nonempty := Finsupp.support_nonempty_iff.2 h
        simp only [c, dif_pos h']
        exact h'.choose_spec
      let H : κ → MvPowerSeries κ R := fun i δ =>
        if c (δ + Finsupp.single i 1) = i then coeff (δ + Finsupp.single i 1) G else 0
      have hH (i : κ) (δ : κ →₀ ℕ) : coeff δ (H i) =
          if c (δ + Finsupp.single i 1) = i then coeff (δ + Finsupp.single i 1) G else 0 := rfl
      have e : G = ∑ i, X i * H i := by
        ext β
        rw [map_sum]
        simp only [X, coeff_monomial_mul, one_mul, hH]
        by_cases hβ : β = 0
        · subst hβ
          rw [hG 0 (by simp)]
          refine (Finset.sum_eq_zero fun i _ => ?_).symm
          rw [if_neg]
          intro hle
          have := hle i
          simp at this
        · rw [Finset.sum_eq_single (c β)]
          · have hle : Finsupp.single (c β) 1 ≤ β := by
              rw [Finsupp.single_le_iff]
              exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (hc β hβ))
            rw [if_pos hle, tsub_add_cancel_of_le hle, if_pos rfl]
          · intro i _ hi
            split_ifs with h1 h2
            · rw [tsub_add_cancel_of_le h1] at h2
              exact absurd h2.symm hi
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [e, pow_succ']
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ fun δ hδ => ?_)
      rw [hH]
      split_ifs
      · exact hG _ (by rw [map_add, Finsupp.degree_single]; omega)
      · rfl

end Pow

end ArtinAllFieldsProofs.WeightedGradedCompletion

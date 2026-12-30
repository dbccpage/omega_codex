import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.SignedVectorValues
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part02

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem theta_nsmul_add_mem_sections (hN : ThetaFunctionFirstStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (m : ℕ) (A : T.M) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) (hA : T.IsFixedOverSubfield L A) :
    (fun X => T.ϑ (m • X + A)) ∈ T.Sec L (m ^ 2) (m • A) := by
  rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
  intro B hB hsB
  obtain ⟨σ, hσ, hsum⟩ := exists_signs_sum_eq m hm
  obtain ⟨ε, hε⟩ := hT.o3
  have hsB' : ∑ j, B j = (m : ℤ) • A := by rw [hsB, natCast_zsmul]
  have hσσ : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  let i0 : Fin (m ^ 2) := ⟨0, by positivity⟩
  let e : Fin (m ^ 2) → Ω := fun i => if σ i = 1 then 1 else ((ε : ℤ) : Ω)
  have hε0 : ((ε : ℤ) : Ω) ≠ 0 := by
    rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> simp
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    by_cases h : σ i = 1
    · simp [e, h]
    · simp only [e, h, if_false]; exact hε0
  have hth : ∀ i Y, T.ϑ (σ i • Y) = e i * T.ϑ Y := by
    intro i Y
    rcases hσ i with h | h
    · simp [e, h]
    · have h' : σ i ≠ 1 := by rw [h]; norm_num
      simp only [e, h', if_false, h, neg_one_zsmul]
      exact hε Y
  let E : Ω := ∏ i, e i
  have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => he0 i
  have hEL : E ∈ L := by
    refine prod_mem fun i _ => ?_
    by_cases h : σ i = 1
    · simp only [e, h, if_true]; exact one_mem L
    · simp only [e, h, if_false]; exact intCast_mem L _
  let C : Fin (m ^ 2 + 1) → T.M := Fin.cons A B
  have hC : ∀ j, T.IsFixedOverSubfield L (C j) := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [C] using hA
    · simpa [C] using hB j
  let s : Option (Fin (m ^ 2)) → ℤ := fun k => Option.elim k 1 (fun _ => -1)
  have hp1 : ∀ c : ℤ, (c = 1 ∨ c = -1) → ¬ (p : ℤ) ∣ c := by
    intro c hc hd
    have hd1 : (p : ℤ) ∣ 1 := by
      rcases hc with rfl | rfl
      · exact hd
      · exact dvd_neg.mp hd
    have := Int.eq_one_of_dvd_one (by positivity) hd1
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this
  have hmm : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have H := regular_theta_zpow_prod hN hp hU T hT L hL C hC (SignedPullbackVectorFamily (m ^ 2) m i0 σ)
    (signedPullbackVectorFamily_injective (m ^ 2) m hmm i0 σ hσ) s
    (by intro k; cases k <;> simp [s])
    (by
      intro k
      cases k with
      | none => rw [signedPullbackVectorFamily_none_zero]; exact fun hd => hpm (Int.natCast_dvd_natCast.mp hd)
      | some i => rw [signedPullbackVector_some_zero]; exact hp1 _ (hσ i))
    (by
      rw [Fintype.sum_option]
      simp only [s, Option.elim, signedPullbackVectorFamily_none_zero, signedPullbackVector_some_zero, one_mul, neg_one_mul,
        Finset.sum_neg_distrib, hsum]
      ring)
    (by
      rw [Fintype.sum_option]
      simp only [s, Option.elim, signedPullbackVectorFamily_none_zero, signedPullbackVector_some_zero, one_mul, neg_one_mul,
        Finset.sum_neg_distrib, sq, hσσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      push_cast; ring)
    (by
      intro j
      rw [Fintype.sum_option]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [s, Option.elim, signedPullbackVectorFamily_none_zero, signedPullbackVector_some_zero, signedPullbackVectorFamily_none_one, signedPullbackVectorFamily_some_succ_zero,
          one_mul, neg_one_mul, Finset.sum_neg_distrib, ← mul_assoc, hσσ, mul_one]
        simp
      · simp only [s, Option.elim, signedPullbackVectorFamily_none_zero, signedPullbackVector_some_zero, signedPullbackVectorFamily_none_succ_succ, signedPullbackVectorFamily_some_succ_succ,
          one_mul, neg_one_mul, Finset.sum_neg_distrib, ← mul_assoc, hσσ, mul_zero]
        simp)
  have hsn : s none = 1 := rfl
  have hss : ∀ i, s (some i) = -1 := fun _ => rfl
  have hs1 : ¬ (s none < 0) := by rw [hsn]; norm_num
  have hs2 : ∀ i, s (some i) < 0 := fun i => by rw [hss]; norm_num
  have H' := ThetaVarietyData.isRationalPeriodicFunction_const_mul T E hEL H
  refine ThetaVarietyData.isRationalPeriodicFunction_congr T H' (fun X hX => ?_) (fun X => ?_)
  · rw [Fintype.prod_option, if_neg hs1, one_mul,
      Finset.prod_congr rfl (fun i _ => if_pos (hs2 i))]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [intCombination_pullbackVector_some T (m : ℤ) i0 σ i X A B hsB', hth]
    exact mul_ne_zero (he0 i) (Finset.prod_ne_zero_iff.1 hX i (Finset.mem_univ _))
  · rw [Fintype.prod_option, hsn, zpow_one, intCombination_pullbackVector_none, natCast_zsmul]
    have e3 : ∀ i, T.ϑ (T.intLinearCombination (SignedPullbackVectorFamily (m ^ 2) (m : ℤ) i0 σ (some i)) (Fin.cons X C)) ^ s (some i)
        = (e i * T.ϑ (X + B i))⁻¹ := fun i => by
      rw [intCombination_pullbackVector_some T (m : ℤ) i0 σ i X A B hsB', hth, hss, zpow_neg, zpow_one]
    rw [Finset.prod_congr rfl (fun i _ => e3 i), Finset.prod_inv_distrib, Finset.prod_mul_distrib]
    simp only [ThetaVarietyData.ThetaTranslateProduct, E]
    field_simp
    exact mul_div_mul_left _ _ hE0

end PadicSections.G.ThetaVarieties

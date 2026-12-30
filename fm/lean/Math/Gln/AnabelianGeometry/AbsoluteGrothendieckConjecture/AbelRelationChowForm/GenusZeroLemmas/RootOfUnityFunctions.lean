import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroLemmas.RootOfUnityMultiplicativity

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem genusZero_rootOfUnityFunctions_holds : AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant.CommonHomOnPPowerRootsOfUnity p := by
  intro N φ hN he h0 hc hnorm
  have hm := exists_int_map_compatibleRoot_pow hN hc he h0
  have hg : ∀ ν, ∃ g : ℤ, (p : ℂ_[p]) ^ ν * φ ⟨0, by omega⟩ (eps p ν) = g := by
    intro ν
    obtain ⟨k, hk⟩ := hm ν (p ^ ν)
    rw [compatibleRoot_pow_prime_pow_eq_one he, h0] at hk
    exact ⟨-k, by push_cast at hk ⊢; linear_combination -hk⟩
  choose g hg using hg
  have hstep : ∀ ν, ((-g (ν + 1) : ℤ) : ℤ_[p]) - ((-g ν : ℤ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ ν} := by
    intro ν
    obtain ⟨k, hk⟩ := hm (ν + 1) p
    rw [he.2.2] at hk
    have e : g ν - g (ν + 1) = (p : ℤ) ^ ν * k := by
      apply Int.cast_injective (α := ℂ_[p])
      push_cast
      linear_combination -(hg ν) + hg (ν + 1) + (p : ℂ_[p]) ^ ν * hk
    rw [Ideal.mem_span_singleton]
    refine ⟨(k : ℤ_[p]), ?_⟩
    have e' : ((g ν - g (ν + 1) : ℤ) : ℤ_[p]) = (((p : ℤ) ^ ν * k : ℤ) : ℤ_[p]) := by rw [e]
    push_cast at e' ⊢
    linear_combination e'
  obtain ⟨L, hL⟩ := exists_limit_sub_mem_span_pow _ hstep
  refine ⟨L, ?_, ?_⟩
  · intro hL0
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (hL 1)
    rw [hL0, zero_sub, norm_neg] at h2
    have hprim : IsPrimitiveRoot (eps p 1) (p ^ 1) := by
      rw [pow_one, IsPrimitiveRoot.iff_orderOf]
      exact orderOf_eq_prime ((he.2.2 0).trans he.1) he.2.1
    have hpn : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [show (p : ℂ_[p]) = GaussFieldAbelConverse.zc p p from (map_natCast _ _).symm, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, PadicInt.norm_p]
    have h3 : ‖((-g 1 : ℤ) : ℤ_[p])‖ = 1 := by
      rw [← AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, map_intCast, Int.cast_neg, norm_neg, ← hg 1, norm_mul, pow_one,
        hnorm _ 1 _ zero_lt_one hprim, hpn, pow_one]
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      field_simp
    rw [h3] at h2
    have : (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := by
      rw [Nat.cast_one, zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    linarith
  · intro i ν a
    set a' := (PadicInt.toZModPow ν a).val with ha'
    obtain ⟨k, hk⟩ := hm ν a'
    obtain ⟨k3, hk3⟩ := (hc _ _ (tor_pair_compatibleRoot_pow he ν a' a') i ⟨0, by omega⟩).2.2
    have hX : (p : ℂ_[p]) ^ ν * φ i (eps p ν ^ a') + GaussFieldAbelConverse.zc p (L * a) =
        GaussFieldAbelConverse.zc p ((a' : ℤ_[p]) * g ν + (p : ℤ_[p]) ^ ν * ((k + k3 : ℤ) : ℤ_[p]) + L * a) := by
      simp only [map_add, map_mul, map_pow, map_natCast, map_intCast]
      push_cast
      linear_combination (p : ℂ_[p]) ^ ν * hk3 + (p : ℂ_[p]) ^ ν * hk + (a' : ℂ_[p]) * hg ν
    rw [hX, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, ← zpow_natCast, ← zpow_neg]
    apply (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2
    have e : (a' : ℤ_[p]) * g ν + (p : ℤ_[p]) ^ ν * ((k + k3 : ℤ) : ℤ_[p]) + L * a =
        (L - ((-g ν : ℤ) : ℤ_[p])) * a + (g ν : ℤ_[p]) * ((a' : ℤ_[p]) - a) +
          (p : ℤ_[p]) ^ ν * ((k + k3 : ℤ) : ℤ_[p]) := by push_cast; ring
    rw [e]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ (hL ν)) (Ideal.mul_mem_left _ _ (val_toZModPow_sub_mem_span_pow ν a)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas

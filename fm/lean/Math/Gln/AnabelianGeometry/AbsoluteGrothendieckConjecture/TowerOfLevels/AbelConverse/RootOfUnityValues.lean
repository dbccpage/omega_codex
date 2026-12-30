import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroLemmas.RootOfUnityMultiplicativity

namespace AbsoluteGrothendieck.LevelTower.AbelConverse
open AbsoluteGrothendieck.PointsSpecialisationsForms AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ab_h : ∀ (N : ℕ) (φ : Fin N → ℂ_[p] → ℂ_[p]), 3 ≤ N → isCompatibleRootsOfUnity p (eps p) → (∀ i, φ i 1 = 0) →
    (∀ ζ ζ' : ℂ_[p], DeterminantFactorization.Tor p ![ζ, ζ'] → ∀ e e' : Fin N,
      (e ≠ e' → ∃ k : ℤ, φ e ζ + φ e' ζ⁻¹ = k) ∧
      (∀ e'' : Fin N, e ≠ e' → e ≠ e'' → e' ≠ e'' → ∃ k : ℤ, φ e ζ + φ e' ζ' + φ e'' (ζ * ζ')⁻¹ = k) ∧
      ∃ k : ℤ, φ e ζ - φ e' ζ = k) →
    ∃ hh : ℤ_[p], ∀ (i : Fin N) (ν : ℕ) (a : ℤ_[p]),
      ‖(p : ℂ_[p]) ^ ν * φ i (eps p ν ^ (PadicInt.toZModPow ν a).val) + GaussFieldAbelConverse.zc p (hh * a)‖ ≤ ((p : ℝ) ^ ν)⁻¹ := by
  intro N φ hN he h0 hc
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
  refine ⟨L, ?_⟩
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
end AbsoluteGrothendieck.LevelTower.AbelConverse

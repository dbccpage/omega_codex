import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.WeightZeroVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound
variable {p : ℕ} [Fact p.Prime]

theorem weight_zero_hom_eq_zero_of_conj_cyclotomic_pow_atEveryPrime (hT : AbsoluteGrothendieck.SenSplittingMarkedGroup.TateTwistNoInvariantsAtEveryPrime p) (hp2 : 2 ≤ p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type}
    [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) (V : Subgroup F) {H H1 : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    {ψ : V → ℂ_[p]} (hψ : isCyclotomicEigenHom p ρ V H 0 ψ) (y : V) (e : Multiplicative ℤ_[p] →* V)
    (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = y)
    (hm : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∃ t : V,
      ρ σ (y : F) = ((t * e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * t⁻¹ : V) : F)) :
    ψ y = 0 := by
  have hsub : ∀ u v : V, ψ (u * v) = ψ u + ψ v := hψ.1.2
  refine hT hp2 (H ⊓ H1) (-1) (ψ y) (by rw [Subgroup.coe_inf]; exact hH.inter hH1) (by norm_num) ?_
  intro σ hσ
  obtain ⟨t, ht⟩ := hm ⟨σ, hHH0 hσ.1⟩ hσ.2
  have hmem : ρ ⟨σ, hHH0 hσ.1⟩ (y : F) ∈ V := by rw [ht]; exact SetLike.coe_mem _
  have h1 := hψ.2 ⟨σ, hHH0 hσ.1⟩ hσ.1 y hmem
  have h2 : (⟨ρ ⟨σ, hHH0 hσ.1⟩ (y : F), hmem⟩ : V) =
      t * e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ)) * t⁻¹ := Subtype.ext ht
  rw [h2, AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.additive_conj_eq hsub, AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.map_ofAdd_eq_mul_map_ofAdd_one hψ.1.1 hsub e he, he1] at h1
  simp only [zpow_zero, Units.val_one, map_one, one_mul] at h1
  have hne : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := by
    have := chiPow_ne σ 1
    rwa [chiPow_eq, zpow_one] at this
  rw [chiPow_eq, ← h1, zpow_neg_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem hom_marked_eq_zero_of_no_weight_one_atEveryPrime (hT : AbsoluteGrothendieck.SenSplittingMarkedGroup.TateTwistNoInvariantsAtEveryPrime p) (hp2 : 2 ≤ p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type}
    [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) (hW : OnlyWeightsZeroOne p ρ) (V : Subgroup F)
    (hVo : IsOpen (V : Set F)) {H H1 : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hdec : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ →
        ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → V → ℂ_[p]) (k : Fin n → ℤ),
          (∀ i, isCyclotomicEigenHom p ρ V H (k i) (ψ i)) ∧ φ = fun u => ∑ i, c i * ψ i u)
    (hno : ∀ φ ∈ HomsOfWeight₂ p ρ V 1, φ = 0) (y : V) (e : Multiplicative ℤ_[p] →* V)
    (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = y)
    (hm : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∃ t : V,
      ρ σ (y : F) = ((t * e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * t⁻¹ : V) : F))
    (φ : V → ℂ_[p]) (hφ : isContinuousHomToCp p V φ) : φ y = 0 := by
  obtain ⟨n, c, ψ, k, hψ, rfl⟩ := hdec φ hφ
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hz : ψ i = 0
  · simp [hz]
  rcases hW V H (k i) (ψ i) hVo hH hHH0 hz (hψ i) with hk | hk
  · have h0 := hψ i
    rw [hk] at h0
    rw [weight_zero_hom_eq_zero_of_conj_cyclotomic_pow_atEveryPrime hT hp2 ρ V hH hH1 hHH0 h0 y e he he1 hm, mul_zero]
  · have h1 := hψ i
    rw [hk] at h1
    exact absurd (hno (ψ i) ⟨H, hH, hHH0, h1⟩) hz

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence

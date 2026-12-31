import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.WeightZeroForm.WeightZeroProjection

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Og
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
variable {l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem form_eq_neg_of_weight_zero_hom (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) (hl : SupportedInBidegrees p ρ V {(1, 0)} l)
    (hy : PYy p ρ T l V y (TotalAndWeightOneDegreeBelow 2 1)) {m : F → ℂ_[p]} (hm : (fun v : V => m v) ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 0) : y m = -l m := by
  have l1 : l 1 = 0 := hl.2 (0, 0) (by simp) 1 ⟨[], [], rfl, rfl, by simp, by simp, by funext v; simp⟩
  have ha : ∀ u v : V, m (u * v : V) = m u + m v := (mem_hm_of_mem_hw p ρ hm).1.2
  have h1 : m (1 : V) = 0 := padicHom_map_one₂ p (mem_hm_of_mem_hw p ρ hm)
  by_cases h0 : ∀ v ∈ V, m v = 0
  · rw [hy.1 m h0, hl.1 m h0, neg_zero]
  push Not at h0
  obtain ⟨z, hz, hne⟩ := h0
  have := form_secondDifference_eq_neg_form_difference hT hS hV hl.1 hy (m := fun v : V => m v * m v)
    ⟨[fun v => m v, fun v => m v], [], rfl, rfl, by simpa using hm, by simp, by funext v; simp⟩ ⟨z, hz⟩
    (g := (2 * m z) • m) (g' := (2 * m z) • m + (m z * m z) • 1)
    (fun w => by simp only [ha, h1, Pi.smul_apply, smul_eq_mul]; ring)
    (fun w => by simp only [ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring)
  simp only [map_add, map_smul, l1, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) (by linear_combination this)

theorem form_mul_eq_zero_of_weight_zero_homs (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) (hl : SupportedInBidegrees p ρ V {(1, 0)} l)
    (hy : PYy p ρ T l V y (TotalAndWeightOneDegreeBelow 3 1)) {m m' : F → ℂ_[p]} (hm : (fun v : V => m v) ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 0)
    (hm' : (fun v : V => m' v) ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 0) : y (m * m') = 0 := by
  have l1 : l 1 = 0 := hl.2 (0, 0) (by simp) 1 ⟨[], [], rfl, rfl, by simp, by simp, by funext v; simp⟩
  have hy2 : PYy p ρ T l V y (TotalAndWeightOneDegreeBelow 2 1) := ⟨hy.1, fun f hf => hy.2 f (quotientBidegreeFunctionals_mono_bound (by omega) (by omega) hf)⟩
  have ha : ∀ u v : V, m (u * v : V) = m u + m v := (mem_hm_of_mem_hw p ρ hm).1.2
  have h1 : m (1 : V) = 0 := padicHom_map_one₂ p (mem_hm_of_mem_hw p ρ hm)
  have key : ∀ m' : F → ℂ_[p], (fun v : V => m' v) ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 0 → ∀ z : V,
      m' z * y (m * m) + 2 * m z * y (m * m') = 0 := by
    intro m' hm' z
    have ha' : ∀ u v : V, m' (u * v : V) = m' u + m' v := (mem_hm_of_mem_hw p ρ hm').1.2
    have l2 := hl.2 (2, 0) (by simp) (m * m)
      ⟨[fun v => m v, fun v => m v], [], rfl, rfl, by simpa using hm, by simp, by funext v; simp⟩
    have l3 := hl.2 (2, 0) (by simp) (m * m')
      ⟨[fun v => m v, fun v => m' v], [], rfl, rfl, by simpa using ⟨hm, hm'⟩, by simp, by funext v; simp⟩
    have := form_secondDifference_eq_neg_form_difference hT hS hV hl.1 hy (m := fun v : V => m v * (m v * m' v))
      ⟨[fun v => m v, fun v => m v, fun v => m' v], [], rfl, rfl, by simpa using ⟨hm, hm'⟩, by simp,
        by funext v; simp⟩ z
      (g := m' z • (m * m) + (2 * m z) • (m * m') + (2 * m z * m' z) • m + (m z * m z) • m')
      (g' := m' z • (m * m) + (2 * m z) • (m * m') + (2 * m z * m' z) • m + (m z * m z) • m' + (m z * m z * m' z) • 1)
      (fun w => by simp only [ha, ha', h1, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring)
      (fun w => by simp only [ha, ha', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring)
    simp only [map_add, map_smul, l1, l2, l3, smul_eq_mul, form_eq_neg_of_weight_zero_hom hT hS hV hl hy2 hm, form_eq_neg_of_weight_zero_hom hT hS hV hl hy2 hm'] at this
    linear_combination this
  by_cases h0 : ∀ v ∈ V, m v = 0
  · exact hy.1 _ fun v hv => by simp [h0 v hv]
  push Not at h0
  obtain ⟨z, hz, hne⟩ := h0
  have a : y (m * m) = 0 := mul_left_cancel₀ (mul_ne_zero three_ne_zero hne) (by linear_combination key m hm ⟨z, hz⟩)
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) (by linear_combination key m' hm' ⟨z, hz⟩ - m' z * a)

end
end AbsoluteGrothendieck.DepthThreeToAllJets.Og

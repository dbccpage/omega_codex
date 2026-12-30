import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.WeightZeroForm.LowDegreePolynomials

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Og
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
variable {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem exists_weightZeroForm_depthFour (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) (hl : SupportedInBidegrees p ρ V {(1, 0)} l)
    (h2 : ExistsNilpotentPartFormula p ρ T l V (TotalDegreeBelow 2)) (h4 : ExistsNilpotentPartFormula p ρ T l V (TotalAndWeightOneDegreeBelow 4 1)) :
    ∃ y0 : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], PYy p ρ T l V y0 (TotalAndWeightOneDegreeBelow 4 1) ∧ PYy p ρ T l V y0 (TotalAndWeightOneDegreeBelow 3 1) ∧
      PYy p ρ T l V y0 (TotalDegreeBelow 2) ∧
      (∀ j, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ k : ℂ_[p], k ≠ 0 → f ∈ T.maxGenEigenspace k → y0 f = 0) ∧
      ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ BidegreeSpan p ρ V (TotalDegreeBelow 3) → y0 (fun w => m w - m 1) = -l m := by
  obtain ⟨y, hy⟩ := h4
  obtain ⟨y2, hy2⟩ := h2
  obtain ⟨y0, s0, h⟩ := exists_form_weightZero_projection hT hS hV hy.1
  have h0 : ∀ j, ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ k : ℂ_[p], k ≠ 0 → f ∈ T.maxGenEigenspace k → y0 f = 0 :=
    fun j f hf k hk hk' => by rw [h j f hf k hk', if_neg hk]
  have p4 : PYy p ρ T l V y0 (TotalAndWeightOneDegreeBelow 4 1) := ⟨s0, np_eq_rf_weightZeroPart hT hS hV hl (by omega) hy (h0 4) fun e he hk => by
    rw [h 4 e (quotientBidegreeFunctionals_mono_bound (by omega) (by omega) he) 0 hk, if_pos rfl]⟩
  have p3 : PYy p ρ T l V y0 (TotalAndWeightOneDegreeBelow 3 1) := ⟨s0, fun f hf => p4.2 f (quotientBidegreeFunctionals_mono_bound (by omega) (by omega) hf)⟩
  have p2 : PYy p ρ T l V y0 (TotalAndWeightOneDegreeBelow 2 1) := ⟨s0, fun f hf => p4.2 f (quotientBidegreeFunctionals_mono_bound (by omega) (by omega) hf)⟩
  rw [← dg_self_eq_dj] at hy2
  have q2 : PYy p ρ T l V y2 (TotalAndWeightOneDegreeBelow 2 1) := ⟨hy2.1, fun f hf => hy2.2 f (quotientBidegreeFunctionals_mono_bound (by omega) (by omega) hf)⟩
  refine ⟨y0, p4, p3, ?_, h0, fun m hm => ?_⟩
  · rw [← dg_self_eq_dj]
    refine ⟨s0, np_eq_rf_weightZeroPart hT hS hV hl le_rfl hy2 (h0 2) fun e he hk => sub_eq_zero.1 ?_⟩
    exact form_eq_zero_of_restrict_mem_span (κ := y0 - y2) (fun m hm => by simp [s0 m hm, hy2.1 m hm])
      (fun m hm => by rw [LinearMap.sub_apply, form_eq_neg_of_weight_zero_hom hT hS hV hl p2 hm, form_eq_neg_of_weight_zero_hom hT hS hV hl q2 hm, sub_self])
      (hT.hom 0 e (sk_DG_subset_sk_DJ p 1 2 he) (by simpa using hk))
  let κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := y0 - (LinearMap.proj (1 : F) : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]).smulRight (y0 1) + l
  have hκ : ∀ m : F → ℂ_[p], κ m = y0 (fun w => m w - m 1) + l m := fun m => by
    rw [show (fun w => m w - m 1) = m - m 1 • (1 : F → ℂ_[p]) from funext fun w => by simp, map_sub, map_smul]
    rfl
  refine eq_neg_of_add_eq_zero_left ((hκ m).symm.trans (form_eq_zero_of_restrict_mem_span (κ := κ) (fun m hm => ?_) ?_ hm))
  · rw [hκ, hl.1 m hm, s0 _ fun v hv => by rw [hm v hv, hm 1 V.one_mem, sub_self], add_zero]
  rintro m ⟨⟨a, b⟩, hd, hm⟩
  rw [hκ]
  by_cases hb : b = 0
  · subst hb
    have hm0 := hm
    obtain ⟨l0, l1, e0, e1, m0, -, e⟩ := hm
    rw [List.length_eq_zero_iff.1 e1, List.prod_nil, mul_one] at e
    let X := Function.ExtendByZero.linearMap ℂ_[p] (Subtype.val : V → F)
    have hX : ∀ (h : V → ℂ_[p]) (v : V), X h v = h v := fun h v => Subtype.val_injective.extend_apply h 0 v
    have e1 := congrFun e 1
    simp only [OneMemClass.coe_one] at e1
    match l0, e0, m0, e, e1 with
    | [], e0, _, e, e1 =>
      rw [hl.2 _ (by simp [← show 0 = a from e0]) m hm0, s0 _ fun v hv => by
        rw [e1, congrFun e ⟨v, hv⟩]; simp, add_zero]
    | [φ], _, m0, e, e1 =>
      have hφ : (fun v : V => m v) ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 0 := by rw [e]; simpa using m0
      have : m 1 = 0 := padicHom_map_one₂ p (mem_hm_of_mem_hw p ρ hφ)
      simp only [this, sub_zero]
      exact add_eq_zero_iff_eq_neg.2 (form_eq_neg_of_weight_zero_hom hT hS hV hl p2 hφ)
    | [φ, ψ], e0, m0, e, e1 =>
      have hφ := m0 φ (by simp)
      rw [hl.2 _ (by simp [← show 2 = a from e0]) m hm0, add_zero, ← form_mul_eq_zero_of_weight_zero_homs hT hS hV hl p3 (m := X φ) (m' := X ψ)
        (by simpa only [hX] using hφ) (by simpa only [hX] using m0 ψ (by simp))]
      refine form_congr_of_supported s0 fun v hv => ?_
      rw [e1, congrFun e ⟨v, hv⟩, Pi.mul_apply, hX φ ⟨v, hv⟩, hX ψ ⟨v, hv⟩]
      simp [padicHom_map_one₂ p (mem_hm_of_mem_hw p ρ hφ)]
    | _ :: _ :: _ :: _, e0, _, _, _ => simp [TotalDegreeBelow] at e0 hd; omega
  · obtain ⟨e, he, e1, e2⟩ := exists_eigenfunctional_of_bidegree hT.toTlA (a, b) (Submodule.subset_span ⟨_, rfl, hm⟩)
    rw [hl.2 _ (by simp [hb]) m hm, add_zero, form_congr_of_supported s0 (m' := e) fun v hv => (e1 ⟨v, hv⟩).symm]
    exact weightZeroForm_eq_zero_of_eigenvalue_ne_zero hT hS hV s0 h0 ((mem_functionalsOfOrderLt _).1 he) (Nat.cast_ne_zero.2 hb) e2

end
end AbsoluteGrothendieck.DepthThreeToAllJets.Og

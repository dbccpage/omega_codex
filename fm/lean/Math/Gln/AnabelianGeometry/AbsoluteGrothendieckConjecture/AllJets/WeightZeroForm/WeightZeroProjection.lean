import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.WeightZeroForm.WeightZeroSupport

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Og
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule (boundedExponents bdeg_fst_add_snd)

theorem np_eq_rf_weightZeroPart (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hl : SupportedInBidegrees p ρ V {(1, 0)} l) {y y0 : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {j b : ℕ} (hb : b ≤ j)
    (hy : PYy p ρ T l V y (TotalAndWeightOneDegreeBelow j b))
    (h0 : ∀ e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ μ : ℂ_[p], μ ≠ 0 → e ∈ T.maxGenEigenspace μ → y0 e = 0)
    (h1 : ∀ e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - 1) j), e ∈ T.maxGenEigenspace 0 → y0 e = y e) :
    ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), ∀ z ∈ V, CorrectedNilpotentPart T l f z = RightDefectOperator y0 f z := by
  obtain ⟨H, R, x, w, hF, κ, hκ, hc⟩ := hT.coef
  choose e he e1 e2 using exists_monomial_eigenfunctional hT.toTlA hF
  intro f hf
  refine fun z hz => sub_eq_zero.1 (show (CorrectedNilpotentPart T l - RightDefectOperator y0) f z = 0 from
    (Submodule.span_le (p := (functionsVanishingOn₂ p (V : Set F)).comap (CorrectedNilpotentPart T l - RightDefectOperator y0))).2 ?_ (hT.memSpanWeights _ _ f hf) z hz)
  clear hz z
  rintro f ⟨hf2, k, -, -, hk⟩
  have hf := quotientBidegreeFunctionals_mono_bound le_rfl (Or.inl hb) hf2
  have hC := fun s => contraction_mem_maxGenEigenspace_sub hT.toTlA (hκ s) hf hk
  have hN := np_mem_SK_and_maxGenEigenspace hT.toTlA hS hl hf hk
  have ex : ∀ (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), ∀ z ∈ V,
      RightDefectOperator y f z = (∑ s ∈ boundedExponents R j, y (DifferenceContractionEnd (κ s) f) • e s) z := fun y z hz => by
    rw [rightDefectOperator_eq_sum_monomials hF hc hf y ⟨z, hz⟩, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [← e1 s ⟨z, hz⟩]; rfl
  suffices h : ∀ z ∈ V, CorrectedNilpotentPart T l f z = (∑ s ∈ boundedExponents R j, y0 (DifferenceContractionEnd (κ s) f) • e s) z from
    fun z hz => sub_eq_zero.2 ((h z hz).trans (ex y0 z hz).symm)
  refine eq_on_subgroup_of_weights_ne hT.toTlA hV k (Submodule.mem_iSup_of_mem _ ((mem_functionalsOfOrderLt hT.toTlA).2 hN.1)) hN.2
    (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (he s)) (fun z hz => ?_) (boundedExponents R j)
    (fun s => (y (DifferenceContractionEnd (κ s) f) - y0 (DifferenceContractionEnd (κ s) f)) • e s) (fun s => Submodule.smul_mem _ _ (he s)) (fun s => ?_)
    fun z hz => ?_
  · simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [e2 s ⟨z, hz⟩]
    by_cases h : (k : ℂ_[p]) - (exponentBidegree w s).2 = 0
    · rw [sub_eq_zero.1 h]; ring
    · rw [h0 _ (hC s).1 _ h (hC s).2]; ring
  · by_cases h : (k : ℂ_[p]) - (exponentBidegree w s).2 = 0
    · refine ⟨k + 1, by simp, fun z hz => ?_⟩
      by_cases hs : s = 0
      · have := e1 s ⟨z, hz⟩
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, e2 s ⟨z, hz⟩, this]
        simp [hs]
      · have hd : 1 ≤ (exponentBidegree w s).1 + (exponentBidegree w s).2 := by
          rw [bdeg_fst_add_snd]
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs
          exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        rw [h1 _ ((hT.st j j f hf).2.2.2 1 _ (supportedInBidegrees_mono p ρ (hκ s) (by rintro _ rfl; exact hd))).1 (h ▸ (hC s).2)]
        simp
    · refine ⟨(exponentBidegree w s).2, fun h' => h (by rw [h', sub_self]), fun z hz => ?_⟩
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, e2 s ⟨z, hz⟩]; ring
  · rw [hy.2 f hf2 z hz, ex _ z hz]
    simp only [Finset.sum_apply, sub_smul, Pi.sub_apply, Finset.sum_sub_distrib]

theorem form_secondDifference_eq_neg_form_difference (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) {l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : Sup V l)
    {n : ℕ} (hy : PYy p ρ T l V y (TotalAndWeightOneDegreeBelow (n + 1) 1)) {m : V → ℂ_[p]} (hm : m ∈ Mon p ρ V (n + 1, 0)) (z : V)
    {g g' : F → ℂ_[p]} (hg : ∀ w : V, g w = m (z * w) - m z - m w + m 1) (hg' : ∀ w : V, g' w = m (w * z) - m w) :
    y g = -l g' := by
  obtain ⟨f, hf, e1, e2⟩ := hT.mon _ m hm
  have hf1 : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (n + 1) 1) := quotientBidegreeFunctionals_mono p ρ V (fun d hd => by
    have h1 := Prod.lt_iff.1 hd
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq]
    omega) hf
  have a := hy.2 f hf1 z z.2
  have b := ts_apply_eq_mul_of_apply_eq_mul hT hS hV (quotientBidegreeFunctionals_mono_bound (b := n + 1) le_rfl (Or.inr le_rfl) hf1) e2 z
  have c : RightDefectOperator y f z = y g := form_congr_of_supported hy.1 fun w hw => by
    have := e1 (z * ⟨w, hw⟩)
    rw [hg ⟨w, hw⟩, e1 z, e1 ⟨w, hw⟩]
    exact (congrArg (fun t => t - _ - _) this).trans (by ring)
  have d : DifferenceContractionEnd l f z = l g' := form_congr_of_supported hl fun w hw => by
    have := e1 (⟨w, hw⟩ * z)
    rw [hg' ⟨w, hw⟩, e1 ⟨w, hw⟩]
    exact (congrArg (fun t => t - _) this).trans (by ring)
  simp only [CorrectedNilpotentPart, LinearMap.sub_apply, Pi.sub_apply, b, e2 z, c, d] at a
  linear_combination -a

end
end AbsoluteGrothendieck.DepthThreeToAllJets.Og

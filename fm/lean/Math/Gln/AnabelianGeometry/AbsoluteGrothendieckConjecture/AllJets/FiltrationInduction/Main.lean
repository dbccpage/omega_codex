import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiltrationInduction.FrameExpansion

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule (boundedExponents bdeg_fst_add_snd)

open Classical in
theorem correctedNilpotentPart_eq_rightDefectOperator (hT : DerivativeWeightProps p ρ T V) (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hV : IsOpenNormalOverN V) {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (y : ℕ → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (hy : ∀ j, PYy p ρ T l V (y j) (TotalAndWeightOneDegreeBelow j 2))
    (y0 : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (h0 : ∀ j, ∀ e ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ μ : ℂ_[p],
      e ∈ T.maxGenEigenspace μ → y0 e = if μ = 0 then y (j + 1) e else 0) (j : ℕ) :
    ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j), ∀ z ∈ V, CorrectedNilpotentPart T l f z = RightDefectOperator y0 f z := by
  obtain ⟨H, R, x, w, hF, κ, hκ, hc⟩ := hT.coef
  choose e he e1 e2 using exists_monomial_eigenfunctional hT.toTlA hF
  induction j with
  | zero => intro f hf z _; rw [quotientBidegreeFunctionals_degree_zero_eq_zero p 0 hf, map_zero, map_zero]
  | succ j ih =>
    intro f hf
    refine fun z hz => sub_eq_zero.1 (show (CorrectedNilpotentPart T l - RightDefectOperator y0) f z = 0 from
      (Submodule.span_le (p := (functionsVanishingOn₂ p (V : Set F)).comap (CorrectedNilpotentPart T l - RightDefectOperator y0))).2 ?_ (hT.memSpanWeights _ _ f hf) z hz)
    clear hz z
    rintro f ⟨hf, k, -, -, hk⟩
    have hC := fun s => contraction_mem_maxGenEigenspace_sub hT.toTlA (hκ s) hf hk
    have hN := np_mem_SK_and_maxGenEigenspace hT.toTlA hS hl hf hk
    have ex : ∀ (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), ∀ z ∈ V,
        RightDefectOperator y f z = (∑ s ∈ boundedExponents R (j + 1), y (DifferenceContractionEnd (κ s) f) • e s) z := fun y z hz => by
      rw [rightDefectOperator_eq_sum_monomials hF hc hf y ⟨z, hz⟩, Finset.sum_apply]
      exact Finset.sum_congr rfl fun s _ => by rw [← e1 s ⟨z, hz⟩]; rfl
    set a := ∑ s ∈ boundedExponents R (j + 1), y0 (DifferenceContractionEnd (κ s) f) • e s with ha
    have am : a ∈ ⨆ j, functionalsOfOrderLt hT.toTlA j := Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (he s)
    have ak : ∀ z ∈ V, T a z = k * a z := fun z hz => by
      simp only [ha, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [e2 s ⟨z, hz⟩, h0 _ _ (hC s).1 _ (hC s).2]
      split_ifs with h
      · rw [sub_eq_zero.1 h]; ring
      · ring
    have fin := fun {ι : Type} => eq_on_subgroup_of_weights_ne (ι := ι) hT.toTlA hV k
      (Submodule.mem_iSup_of_mem _ ((mem_functionalsOfOrderLt hT.toTlA).2 hN.1)) hN.2 am ak
    suffices h : ∀ z ∈ V, CorrectedNilpotentPart T l f z = a z from fun z hz => sub_eq_zero.2 ((h z hz).trans (ex y0 z hz).symm)
    by_cases hk1 : k ≤ 1
    · have hf2 := quotientBidegreeFunctionals_mono_bound (j := j + 1 + 1) (b := 2) (by omega) (by omega) (hT.low _ k f (sk_DG_subset_sk_DJ p _ _ hf) hk)
      refine fin (boundedExponents R (j + 1)) (fun s => (y (j + 1 + 1) (DifferenceContractionEnd (κ s) f) - y0 (DifferenceContractionEnd (κ s) f)) • e s)
        (fun s => Submodule.smul_mem _ _ (he s)) (fun s => ?_) fun z hz => ?_
      · by_cases h : (k : ℂ_[p]) - (exponentBidegree w s).2 = 0
        · refine ⟨k + 1, by simp, fun z _ => ?_⟩
          rw [h0 _ _ (hC s).1 _ (hC s).2, if_pos h]; simp
        · refine ⟨(exponentBidegree w s).2, fun h' => h (by rw [h', sub_self]), fun z hz => ?_⟩
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, e2 s ⟨z, hz⟩]; ring
      · rw [(hy _).2 f hf2 z hz, ex _ z hz]
        simp only [ha, Finset.sum_apply, sub_smul, Pi.sub_apply, Finset.sum_sub_distrib]
    · obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_chain _ a).1 am
      have hh := hF.2.2.2.2.1.2 (fun v : V => CorrectedNilpotentPart T l f v - RightDefectOperator y0 f v) ⟨by
        simp only [fun v : V => ex y0 v v.2]
        exact (hN.1.1.1.sub ((mem_functionalsOfOrderLt _).1 hn).1.1).comp continuous_subtype_val,
        fun u v => correctedNilpotentPart_sub_rightDefect_map_mul hT hl.1 ih hf u v⟩ fun r hr => by
          have := hN.1.2 1 r hr
          rw [one_mul, hN.1.1.2.1] at this
          simp only [this, rf_apply_abelianisationKernel_eq_zero p ρ hf.1 y0 (mem_abelianisationKernel_of_mem_N p hV.2.2 hr), sub_zero]
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hh
      refine fin Finset.univ (fun i => c i • e (Finsupp.single i 1))
        (fun s => Submodule.smul_mem _ _ (he _)) (fun i => ⟨(exponentBidegree w (Finsupp.single i 1)).2, fun h => ?_, fun z hz => ?_⟩)
        fun z hz => ?_
      · have h1 := bdeg_fst_add_snd w (Finsupp.single i 1)
        have h2 : (exponentBidegree w (Finsupp.single i 1)).2 = k := by exact_mod_cast h
        simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
        omega
      · simp only [map_smul, Pi.smul_apply, smul_eq_mul, e2 _ ⟨z, hz⟩]; ring
      · have h3 : _ = CorrectedNilpotentPart T l f z - RightDefectOperator y0 f z := congrFun hc' ⟨z, hz⟩
        rw [ha, ← ex y0 z hz, ← h3, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have x1 : x i 1 = 0 := padicHom_map_one₂ p ⟨(hF.2.2.2.1 i).2.1, hF.2.2.2.2.1.1 i⟩
        have pr : ∀ v : V, ∏ m, x m v ^ (Finsupp.single i 1 : Fin R →₀ ℕ) m = x i v := fun v => by
          simp [Finsupp.single_apply, pow_ite]
        rw [Pi.smul_apply, Pi.smul_apply, e1 _ ⟨z, hz⟩, pr, pr, x1, sub_zero]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiltrationInduction

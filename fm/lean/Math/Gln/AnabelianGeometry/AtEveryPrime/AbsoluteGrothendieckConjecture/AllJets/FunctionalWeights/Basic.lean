import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.CoefficientForms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem lf_mem_SK_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) {S D D' : Set (ℕ × ℕ)} {j : ℕ}
    {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : SupportedInBidegrees p ρ V S κ) (hj : D ⊆ TotalDegreeBelow j)
    (hD : ∀ d1 ∈ S, ∀ d2 : ℕ × ℕ, d1 + d2 ∈ D → d2 ∈ D') {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V D) :
    DifferenceContractionEnd κ f ∈ QuotientBidegreeFunctionals p ρ V D' := by
  refine ⟨⟨continuous_lf_atEveryPrime j hC hV hVo hκ.1 ⟨hf.1.1, hf.1.2.1, fun y => bidegreeSpan_mono p ρ V hj (hf.1.2.2 y)⟩,
    hκ.1 _ fun v _ => by simp, dy_lf_mem_QQ hκ hD hf.1⟩, fun y n hn => ?_⟩
  show κ _ = κ _
  congr 1
  funext u
  rw [← mul_assoc, hf.2 _ n hn]

theorem derivativeBasicProps_of_normal_open_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T)
    (hρ : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) : TlA p ρ T V := by
  obtain ⟨-, -, -, -, -, -, -, -, hSP, hsub⟩ := bidegreeSpanBasicFacts_holds_atEveryPrime p H0 F ρ hC V hV hVo
  have hP : ∀ j b : ℕ, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), f ∈ Pol p V (j + 1) := fun j b f hf =>
    hSP j ⟨hf.1, hf.2.1, fun y => bidegreeSpan_mono p ρ V (dg_subset_dj j b) (hf.2.2 y)⟩
  refine ⟨fun j b => ?_, fun j b f hf => ⟨⟨derivative_mem_bidegreeFunctionals_atEveryPrime j hC hT hV hVo (dg_subset_dj j b) hf.1,
      ((derivative_basic_properties_of_openNormal_atEveryPrime hC hT hρ hV hVo hN).st _ f (hP j b f hf.1)).2.2 hf.2⟩, hP j b f hf.1,
      fun w hw => ⟨translate_mem_quotientBidegreeFunctionals hf ⟨w, hw⟩, translate_sub_mem_quotientBidegreeFunctionals hf ⟨w, hw⟩⟩, fun a κ hκ => ⟨?_, fun a' hκ' => ?_⟩⟩,
    fun j f hf κ hκ => ⟨fun w hw => lf_tr_comm hκ hf ⟨w, hw⟩, fun b hb => lf_senOperator_eq_add_smul_atEveryPrime j hC hT hV hVo hb hf⟩,
    fun j f hf V0 h0 _ => ⟨(derivative_basic_properties_of_openNormal_atEveryPrime hC hT hρ hV hVo hN).loc j V0 h0 f hf, ?_⟩, exists_eigenfunctional_eq_monomial_sub_one_atEveryPrime hC hT hV hVo hN, ?_⟩
  · obtain ⟨S, hS⟩ := hsub (TotalAndWeightOneDegreeBelow j b)
    obtain ⟨P, hPf, hPe⟩ := (poly_difference_finite_dim_atEveryPrime p H0 F ρ hC T hT V hV hVo (j + 1)).2
    let Kr : Submodule ℂ_[p] (F → ℂ_[p]) :=
      { carrier := {f | FactorsThroughCuspQuotient f}
        add_mem' := fun {f g} hf hg y n hn => by rw [Pi.add_apply, Pi.add_apply, hf y n hn, hg y n hn]
        zero_mem' := fun _ _ _ => rfl
        smul_mem' := fun a f hf y n hn => by rw [Pi.smul_apply, Pi.smul_apply, hf y n hn] }
    refine ⟨S ⊓ Kr, Submodule.finiteDimensional_of_le (S₂ := P) fun f hf => ?_, ?_⟩
    · rw [← SetLike.mem_coe, hPe]
      exact hP j b f (hS ▸ hf.1)
    · rw [Submodule.coe_inf, hS]; rfl
  · refine lf_mem_SK_atEveryPrime hC hV hVo hκ (dg_subset_dj j b) (fun d1 h1 d2 h2 => ?_) hf
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    omega
  · have h : SupportedInBidegrees p ρ V {d | a ≤ d.1 + d.2 ∧ a' ≤ d.2} κ := ⟨hκ.1, fun d hd =>
      (not_and_or.1 hd).elim (hκ.2 d) (hκ'.2 d)⟩
    refine lf_mem_SK_atEveryPrime hC hV hVo h (dg_subset_dj j b) (fun d1 h1 d2 h2 => ?_) hf
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    omega
  · obtain ⟨K, hKo, hK⟩ := exists_open_inertia_stable_abelianisationKernel_atEveryPrime hC h0
    exact derivative_eq_zero_on_stable_set_atEveryPrime hC.1.1 hT (finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo hf) hKo hK
  · obtain ⟨H, R, x, w, hFr⟩ := frameExists_holds_atEveryPrime p H0 F ρ hC V hV hVo
    exact ⟨H, R, x, w, hFr, exists_coeffForms_eq_mvPolynomial_coeff hFr⟩

theorem senOperatorBasicFacts_of_prime_atEveryPrime (p : ℕ) [Fact p.Prime] : SenOperatorBasicFactsAtEveryPrime p := fun B c _ hT _ hV =>
  derivativeBasicProps_of_normal_open_atEveryPrime (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) hT.2 (galoisAction_mem_cuspNormalSubgroup_atEveryPrime c) hV.1 hV.2.1 hV.2.2

end

end AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights

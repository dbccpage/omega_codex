import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.CoefficientForms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem dg_subset_dj (j b : ℕ) : TotalAndWeightOneDegreeBelow j b ⊆ TotalDegreeBelow j := fun _ h => h.1

theorem dy_tr_apply {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D) (w : V) (y : F) (v : V) :
    dy p V (tr (w : F) f) y v = dy p V f y (v * w) := by
  rw [bidegreeSpan_apply_mul_comm p ρ V D (hf.2.2 y)]
  simp only [dy, tr, LinearMap.coe_mk, AddHom.coe_mk, Subgroup.coe_mul, mul_assoc]
  ring

theorem continuous_translate₂ {f : F → ℂ_[p]} (hf : Continuous f) (w : F) : Continuous (tr w f) :=
  (hf.comp (continuous_const.mul continuous_id)).sub continuous_const

theorem translate_sub_mem_quotientBidegreeFunctionals {j b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) (w : V) :
    tr (w : F) f - f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - 1) b) := by
  refine ⟨⟨(continuous_translate₂ hf.1.1 w).sub hf.1.1, by simp [tr, hf.1.2.1], fun y => ?_⟩, fun y n hn => ?_⟩
  · refine bidegreeSpan_mono p ρ V ?_ (by
      convert difference_mem_bidegreeSpan_lt p ρ V _ (hf.1.2.2 y) w using 1
      funext v
      rw [← dy_tr_apply hf.1]
      simp only [dy, Pi.sub_apply]
      ring)
    rintro d' ⟨d, hd, h⟩
    have := Prod.lt_iff.1 h
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_setOf_eq] at hd ⊢
    omega
  · show f (w * (y * n)) - f w - f (y * n) = f (w * y) - f w - f y
    rw [← mul_assoc, hf.2 _ n hn, hf.2 _ n hn]

theorem translate_mem_quotientBidegreeFunctionals {j b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) (w : V) :
    tr (w : F) f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) := by
  refine ⟨⟨continuous_translate₂ hf.1.1 w, by simp [tr], fun y => ?_⟩, fun y n hn => ?_⟩
  · convert translate_mem_bidegreeSpan_of_isLowerSet p ρ V _ (fun d d' h hd => ?_) (hf.1.2.2 y) w using 1
    · exact funext (dy_tr_apply hf.1 w y)
    · have h1 := h.1
      have h2 := h.2
      simp only [TotalAndWeightOneDegreeBelow, Set.mem_setOf_eq] at hd ⊢
      omega
  · show f (w * (y * n)) - f w = f (w * y) - f w
    rw [← mul_assoc, hf.2 _ n hn]

theorem lf_mem_SK (hC : Ctx p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) {S D D' : Set (ℕ × ℕ)} {j : ℕ}
    {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : SupportedInBidegrees p ρ V S κ) (hj : D ⊆ TotalDegreeBelow j)
    (hD : ∀ d1 ∈ S, ∀ d2 : ℕ × ℕ, d1 + d2 ∈ D → d2 ∈ D') {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V D) :
    DifferenceContractionEnd κ f ∈ QuotientBidegreeFunctionals p ρ V D' := by
  refine ⟨⟨continuous_lf j hC hV hVo hκ.1 ⟨hf.1.1, hf.1.2.1, fun y => bidegreeSpan_mono p ρ V hj (hf.1.2.2 y)⟩,
    hκ.1 _ fun v _ => by simp, dy_lf_mem_QQ hκ hD hf.1⟩, fun y n hn => ?_⟩
  show κ _ = κ _
  congr 1
  funext u
  rw [← mul_assoc, hf.2 _ n hn]

theorem lf_tr_comm {D : Set (ℕ × ℕ)} {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {f : F → ℂ_[p]}
    (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D) (w : V) : DifferenceContractionEnd κ (tr (w : F) f) = tr (w : F) (DifferenceContractionEnd κ f) := by
  funext y
  show κ _ = κ _ - κ _
  rw [← map_sub]
  refine supported_form_congr hκ fun u => (dy_tr_apply hf w y u).trans ?_
  simp only [dy, Pi.sub_apply, Subgroup.coe_mul, mul_assoc]
  ring

theorem derivativeBasicProps_of_normal_open (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T)
    (hρ : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) : TlA p ρ T V := by
  obtain ⟨-, -, -, -, -, -, -, -, hSP, hsub⟩ := bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo
  have hP : ∀ j b : ℕ, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), f ∈ Pol p V (j + 1) := fun j b f hf =>
    hSP j ⟨hf.1, hf.2.1, fun y => bidegreeSpan_mono p ρ V (dg_subset_dj j b) (hf.2.2 y)⟩
  refine ⟨fun j b => ?_, fun j b f hf => ⟨⟨derivative_mem_bidegreeFunctionals j hC hT hV hVo (dg_subset_dj j b) hf.1,
      ((derivative_basic_properties_of_openNormal hC hT hρ hV hVo hN).st _ f (hP j b f hf.1)).2.2 hf.2⟩, hP j b f hf.1,
      fun w hw => ⟨translate_mem_quotientBidegreeFunctionals hf ⟨w, hw⟩, translate_sub_mem_quotientBidegreeFunctionals hf ⟨w, hw⟩⟩, fun a κ hκ => ⟨?_, fun a' hκ' => ?_⟩⟩,
    fun j f hf κ hκ => ⟨fun w hw => lf_tr_comm hκ hf ⟨w, hw⟩, fun b hb => lf_senOperator_eq_add_smul j hC hT hV hVo hb hf⟩,
    fun j f hf V0 h0 _ => ⟨(derivative_basic_properties_of_openNormal hC hT hρ hV hVo hN).loc j V0 h0 f hf, ?_⟩, exists_eigenfunctional_eq_monomial_sub_one hC hT hV hVo hN, ?_⟩
  · obtain ⟨S, hS⟩ := hsub (TotalAndWeightOneDegreeBelow j b)
    obtain ⟨P, hPf, hPe⟩ := (poly_difference_finite_dim p H0 F ρ hC T hT V hV hVo (j + 1)).2
    let Kr : Submodule ℂ_[p] (F → ℂ_[p]) :=
      { carrier := {f | FactorsThroughCuspQuotient f}
        add_mem' := fun {f g} hf hg y n hn => by rw [Pi.add_apply, Pi.add_apply, hf y n hn, hg y n hn]
        zero_mem' := fun _ _ _ => rfl
        smul_mem' := fun a f hf y n hn => by rw [Pi.smul_apply, Pi.smul_apply, hf y n hn] }
    refine ⟨S ⊓ Kr, Submodule.finiteDimensional_of_le (S₂ := P) fun f hf => ?_, ?_⟩
    · rw [← SetLike.mem_coe, hPe]
      exact hP j b f (hS ▸ hf.1)
    · rw [Submodule.coe_inf, hS]; rfl
  · refine lf_mem_SK hC hV hVo hκ (dg_subset_dj j b) (fun d1 h1 d2 h2 => ?_) hf
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    omega
  · have h : SupportedInBidegrees p ρ V {d | a ≤ d.1 + d.2 ∧ a' ≤ d.2} κ := ⟨hκ.1, fun d hd =>
      (not_and_or.1 hd).elim (hκ.2 d) (hκ'.2 d)⟩
    refine lf_mem_SK hC hV hVo h (dg_subset_dj j b) (fun d1 h1 d2 h2 => ?_) hf
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    omega
  · obtain ⟨K, hKo, hK⟩ := exists_open_inertia_stable_abelianisationKernel hC h0
    exact derivative_eq_zero_on_stable_set hC.1.1 hT (finiteFunction_of_mem_polynomial hC hT hV hVo hf) hKo hK
  · obtain ⟨H, R, x, w, hFr⟩ := frameExists_holds p H0 F ρ hC V hV hVo
    exact ⟨H, R, x, w, hFr, exists_coeffForms_eq_mvPolynomial_coeff hFr⟩

theorem senOperatorBasicFacts_of_prime (p : ℕ) [Fact p.Prime] : SenOperatorBasicFacts p := fun B c _ hT _ hV =>
  derivativeBasicProps_of_normal_open (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c) hT.2 (galoisAction_mem_cuspNormalSubgroup c) hV.1 hV.2.1 hV.2.2

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights

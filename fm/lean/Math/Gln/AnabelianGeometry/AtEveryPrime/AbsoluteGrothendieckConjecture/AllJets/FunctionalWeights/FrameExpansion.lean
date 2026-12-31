import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.FrameExpansion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.HomomorphismWeights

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
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule (boundedExponents translationDifferenceCombination monomialExtendByZero supp_S)
open MvPolynomial
variable {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ}

theorem monomialExtendByZero_mem_and_eigenvector_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    (hFr : Frame p ρ V H x w) (s : Fin R →₀ ℕ) : monomialExtendByZero p V x s ∈ Fn p (ac p ρ) ∧
      T (monomialExtendByZero p V x s) = ((exponentBidegree w s).2 : ℂ_[p]) • monomialExtendByZero p V x s := by
  obtain ⟨-, -, -, -, -, -, -, hxt, -, -⟩ := bidegreeSpanBasicFacts_holds_atEveryPrime p H0 F ρ hC V hV hVo
  have hq : (fun v => ∏ i, x i v ^ s i) ∈ BidegreeSpan p ρ V (TotalDegreeBelow (∑ i, s i + 1)) := by
    refine (hFr.2.2.2.2.2.2 _ _).mpr ⟨monomial s 1, fun t ht => ?_, fun v => ?_⟩
    · have : s = t := by simpa [support_monomial] using ht
      subst this
      simp only [TotalDegreeBelow, Set.mem_setOf_eq]
      rw [SenOperatorOnFunctions.SenLeibnizRule.bdeg_fst_add_snd]; omega
    · simp [eval_monomial, SenOperatorOnFunctions.SenLeibnizRule.finsupp_prod_pow_eq_prod_univ]
  have h1 : monomialExtendByZero p V x s ∈ Fn p (ac p ρ) := finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo (hxt _ _ hq 1)
  refine ⟨h1, ?_⟩
  rw [SenOperatorOnFunctions.Top.weightVectorIsEigenvector_holds_atEveryPrime p hC.1.1 F _ T hT _ h1 H _ hFr.1
    (SenOperatorOnFunctions.SenLeibnizRule.monomialExtendByZero_wt p ρ V H x w hFr.2.1 hFr.2.2.1 hFr.2.2.2.1 s)]
  simp
variable (j : ℕ) (c : (Fin R →₀ ℕ) → V →₀ ℂ_[p])
  (hc : ∀ (s : Fin R →₀ ℕ) (Φ : MvPolynomial (Fin R) ℂ_[p]), (∀ t ∈ Φ.support, t ∈ boundedExponents R j) →
    ((c s).sum fun v t => t * eval (fun i => x i v) Φ) = coeff s Φ)
include hc

theorem translationDifferenceCombination_senOperator_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    (hFr : Frame p ρ V H x w) {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j)) (hTf : T f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j))
    (s : Fin R →₀ ℕ) (hs : s ∈ boundedExponents R j) :
    translationDifferenceCombination p (c s) (T f) = T (translationDifferenceCombination p (c s) f) + ((exponentBidegree w s).2 : ℂ_[p]) • translationDifferenceCombination p (c s) f := by
  obtain ⟨-, -, -, -, -, -, -, -, hSP, -⟩ := bidegreeSpanBasicFacts_holds_atEveryPrime p H0 F ρ hC V hV hVo
  have hfP := hSP j hf
  have hCfn : ∀ s, translationDifferenceCombination p (c s) f ∈ Fn p (ac p ρ) := by
    intro s
    obtain ⟨A, hA⟩ := (SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds_atEveryPrime p hC.1.1 F (ac p ρ) T hT).1
    have e : translationDifferenceCombination p (c s) f = ∑ v ∈ (c s).support,
        c s v • ((fun y => f ((v : F) * y)) - algebraMap ℂ_[p] (F → ℂ_[p]) (f v)) := by
      funext y; rw [SenOperatorOnFunctions.SenLeibnizRule.translationDifferenceCombination_apply]; simp [Finsupp.sum, Finset.sum_apply]
    rw [← hA, SetLike.mem_coe, e]
    refine A.sum_mem fun v _ => A.smul_mem (A.sub_mem ?_ (A.algebraMap_mem _)) _
    have h1 := finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo (mul_left_mem_polynomial hV hfP v)
    rw [← hA] at h1; exact h1
  have hid : ∀ u y, f (u * y) * monomialExtendByZero p V x 0 u - f u * monomialExtendByZero p V x 0 u =
      ∑ s ∈ boundedExponents R j, monomialExtendByZero p V x s u * translationDifferenceCombination p (c s) f y := by
    intro u y
    by_cases hu : u ∈ V
    · rw [SenOperatorOnFunctions.SenLeibnizRule.monomialExtendByZero_mem p V x 0 u hu]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
      rw [left_difference_eq_frame_expansion j c hc hFr hf y ⟨u, hu⟩]
      exact Finset.sum_congr rfl fun s _ => by rw [SenOperatorOnFunctions.SenLeibnizRule.monomialExtendByZero_mem p V x s u hu, mul_comm]
    · simp [SenOperatorOnFunctions.SenLeibnizRule.monomialExtendByZero_of_notMem p V x _ u hu]
  have hT0 : T (monomialExtendByZero p V x 0) = 0 := by rw [(monomialExtendByZero_mem_and_eigenvector_atEveryPrime hC hT hV hVo hFr 0).2]; simp [exponentBidegree]
  have hev : ∀ (y : F) (v : V), dy p V (T f) y v = eval (fun i => x i v) (∑ s ∈ boundedExponents R j, monomial s
      (T (translationDifferenceCombination p (c s) f) y + ((exponentBidegree w s).2 : ℂ_[p]) * translationDifferenceCombination p (c s) f y)) := by
    intro y v
    have key := SenOperatorOnFunctions.SenLeibnizRule.senOperator_difference_eq_sum_atEveryPrime p ρ (SenOperatorOnFunctions.SenOperatorExistence.ext_main_atEveryPrime p) (SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds_atEveryPrime p) (SenOperatorOnFunctions.FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p) hC.1.1 T hT
      (boundedExponents R j) (fun s => monomialExtendByZero p V x s) (fun s => translationDifferenceCombination p (c s) f) (monomialExtendByZero p V x 0) f
      (fun s => ((exponentBidegree w s).2 : ℂ_[p])) (finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo hfP) (fun s => (monomialExtendByZero_mem_and_eigenvector_atEveryPrime hC hT hV hVo hFr s).1) hCfn
      (monomialExtendByZero_mem_and_eigenvector_atEveryPrime hC hT hV hVo hFr 0).1 hT0 (fun s => (monomialExtendByZero_mem_and_eigenvector_atEveryPrime hC hT hV hVo hFr s).2) hid v y
    rw [SenOperatorOnFunctions.SenLeibnizRule.monomialExtendByZero_mem p V x 0 v v.2] at key
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at key
    rw [SenOperatorOnFunctions.SenLeibnizRule.eval_sum_monomial_eq]
    show T f (v * y) - T f v = _
    rw [key]
    exact Finset.sum_congr rfl fun s _ => by rw [SenOperatorOnFunctions.SenLeibnizRule.monomialExtendByZero_mem p V x s v v.2, mul_comm]
  funext y
  rw [leibniz_coeff_eq_poly_coeff p hFr j c hc (T f) hTf y _ (hev y), SenOperatorOnFunctions.SenLeibnizRule.coeff_sum_monomial_ite, if_pos hs]
  simp

omit hc in
theorem derivative_mem_bidegreeFunctionals_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    {D : Set (ℕ × ℕ)} (hD : D ⊆ TotalDegreeBelow j) {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D) : T f ∈ CuspQuotientBidegreeFunctionals p ρ V D := by
  obtain ⟨R, w, L, -, h, -⟩ := directionalLeibnizRule_holds_atEveryPrime p H0 F ρ hC T hT V hV hVo j
  exact (h D hD f hf).1

omit hc in
theorem continuous_lf_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j)) :
    Continuous (DifferenceContractionEnd κ f) := by
  obtain ⟨H, R, x, w, hFr⟩ := frameExists_holds_atEveryPrime p H0 F ρ hC V hV hVo
  choose c hc using fun s => SenOperatorOnFunctions.SenLeibnizRule.exists_sum_eval_eq_coeff p (boundedExponents R j) x hFr.2.2.2.2.2.1 s
  rw [leftAction_eq_sum_translationDifferenceCombination j c hc hFr hκ hf, Finset.sum_fn]
  exact continuous_finsetSum _ fun s _ => (SenOperatorOnFunctions.SenLeibnizRule.translationDifferenceCombination_cont p _ f hf.1).const_smul _

omit hc in
theorem lf_senOperator_eq_add_smul_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {b : ℕ} (hκ : SupportedInBidegrees p ρ V {d | d.2 = b} κ) {f : F → ℂ_[p]}
    (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j)) : DifferenceContractionEnd κ (T f) = T (DifferenceContractionEnd κ f) + (b : ℂ_[p]) • DifferenceContractionEnd κ f := by
  obtain ⟨H, R, x, w, hFr⟩ := frameExists_holds_atEveryPrime p H0 F ρ hC V hV hVo
  choose c hc using fun s => SenOperatorOnFunctions.SenLeibnizRule.exists_sum_eval_eq_coeff p (boundedExponents R j) x hFr.2.2.2.2.2.1 s
  have hTf := derivative_mem_bidegreeFunctionals_atEveryPrime j hC hT hV hVo subset_rfl hf
  rw [leftAction_eq_sum_translationDifferenceCombination j c hc hFr hκ.1 hf, leftAction_eq_sum_translationDifferenceCombination j c hc hFr hκ.1 hTf, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases h : (exponentBidegree w s).2 = b
  · rw [translationDifferenceCombination_senOperator_atEveryPrime j c hc hC hT hV hVo hFr hf hTf s hs, h, map_smul, smul_add, smul_comm]
  · rw [form_comp_extend_monomial_eq_zero_of_not_mem hκ (exponentBidegree w s) h _ (frame_mon p ρ x w hFr.1 hFr.2.1 hFr.2.2.2.1 hFr.2.2.2.2.1.1 s)]
    simp

end

end AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights

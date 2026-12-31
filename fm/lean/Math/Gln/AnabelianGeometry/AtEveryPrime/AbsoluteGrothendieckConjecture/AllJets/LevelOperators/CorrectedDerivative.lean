import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.CorrectedDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Conjugation.BidegreeInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.LevelStability

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {k : ℕ} {D : Set (ℕ × ℕ)}
set_option linter.unusedSectionVars false
variable {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {j b : ℕ}

theorem correctedDerivative_mem_levelFunctionalsSubmodule_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) : ∀ f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b), (T - DifferenceContractionEnd l) f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b) := fun _ hf =>
  Submodule.sub_mem _ (derivative_mem_level₂_atEveryPrime hC hV hT hf) (lf_mem_lev_atEveryPrime hC hV hM (finite_boundedBidegrees j b) hl hf)

theorem sub_lf_mem_level_inf_vanishing_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) : ∀ f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b) ⊓ functionsVanishingOn₂ p (AbelianisationKernel p V),
      (T - DifferenceContractionEnd l) f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b) ⊓ functionsVanishingOn₂ p (AbelianisationKernel p V) := fun f hf =>
  ⟨correctedDerivative_mem_levelFunctionalsSubmodule_atEveryPrime hC hV hM hT hl f hf.1, Submodule.sub_mem _
    ((hT.loc _ f (hT.st j b f (mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV hf.1)).2.1 V hV.2.1 hV.2.2).2 hf.2) fun _ hz => hl _ fun _ hw =>
      (level_mul_sub_eq_conj_of_mem_abelianisationKernel hf.1 hz (st_M_le p V k hw)).trans (hf.2 _ (conj_mem_abelianisationKernel p hz (st_M_le p V k hw)))⟩

theorem leftAction_commutator_and_lowers_level_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) {a : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (ha : SupportedInBidegrees p ρ (st_M p V k) {(0, 1)} a) :
    (∀ g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b), DifferenceContractionEnd a ((T - DifferenceContractionEnd l) g) = (T - DifferenceContractionEnd l) (DifferenceContractionEnd a g) + DifferenceContractionEnd a g) ∧
      (∀ g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j 1), DifferenceContractionEnd a g = 0) ∧ ∀ g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j 2), DifferenceContractionEnd a g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j 1) := by
  refine ⟨fun g hg => ?_, fun g hg => leftAction_eq_zero_of_level_of_disjoint ha.1 (supportedInBidegrees_of_le_atEveryPrime hC hV (st_M_le p V k) ha) ?_ hg, fun g hg =>
    mem_level_one_of_mem_level_two_atEveryPrime hC hV hM (lf_mem_lev_atEveryPrime hC hV hM (finite_boundedBidegrees j 2) ha.1 hg)
      (((hT.st j 2 g (mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV hg)).2.2.2 0 a (supportedInBidegrees_mono p ρ ha fun _ _ => Nat.zero_le _)).2 1
        (supportedInBidegrees_mono p ρ ha (by rintro _ rfl; exact Nat.le_refl 1)))⟩
  · have hs := mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV hg
    have h1 := hT.functionalCondition j g (sk_DG_subset_sk_DJ p j b hs).1 a ha.1
    obtain ⟨c, hc⟩ := exists_leftAction_eq_sum_translate_atEveryPrime (ρ := ρ) hC hM (finite_boundedBidegrees j b) hl
    have h2 : DifferenceContractionEnd a (DifferenceContractionEnd l g) = DifferenceContractionEnd l (DifferenceContractionEnd a g) := by
      rw [hc g hs, hc _ (mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV (lf_mem_lev_atEveryPrime hC hV hM (finite_boundedBidegrees j b) ha.1 hg)), map_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [map_smul, h1.1 w w.2]
    simp only [LinearMap.sub_apply, map_sub, h2, h1.2 1 (supportedInBidegrees_mono p ρ ha (by rintro _ rfl; rfl)), Nat.cast_one, one_smul]
    abel
  · rintro d hd rfl
    exact lt_irrefl _ hd.2

theorem derivative_extend_weight_zero_hom_eq_zero_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T)
    (hρ : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) (hV : IsOpenNormalOverN V) {M : Subgroup F}
    (hM : IsOpenNormalOverN M) (hle : M ≤ V) {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomsKillingCusps p ρ V 0) {w : F} (hw : w ∈ V) :
    T (xt p M w fun v : M => φ ⟨v, hle v.2⟩) w = 0 := by
  have hB := InnerNilpotentPart.DerivativeBasics.derivative_basic_properties_of_openNormal_atEveryPrime hC hT hρ hV.1 hV.2.1 hV.2.2
  obtain ⟨⟨A, hA⟩, -, hL⟩ := SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds_atEveryPrime p hC.1.1 F (ac p ρ) T hT
  have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (ac p ρ) := fun g => by rw [← hA]; rfl
  have hH := mem_hm_of_mem_hw p ρ hφ
  have hP := (hB.ext φ hH).1
  have hx : ∀ v : V, xt p V 1 φ v = φ v := fun v => by simp [xt]
  have h1 := (extend_list_prod_mem_and_apply_eq_zero_atEveryPrime hC hT hM.1 hM.2.1 w [] (by simp)).1
  rw [List.prod_nil] at h1
  have h2 := (hm _).1 (A.sub_mem ((hm _).2 ((FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim_atEveryPrime p H0 F ρ hC T hT V hV.1 hV.2.1 2).1 _ hP).1)
    (A.smul_mem A.one_mem (φ ⟨w, hw⟩)))
  have e : (xt p M w fun v : M => φ ⟨v, hle v.2⟩) = xt p M w 1 * (xt p V 1 φ - φ ⟨w, hw⟩ • 1) := by
    funext y
    by_cases h : y * w⁻¹ ∈ M
    · have hy : y ∈ V := by simpa using V.mul_mem (hle h) hw
      have := hH.1.2 ⟨_, hle h⟩ ⟨w, hw⟩
      rw [show (⟨_, hle h⟩ * ⟨w, hw⟩ : V) = ⟨y, hy⟩ from Subtype.ext (by simp)] at this
      simp only [Pi.mul_apply, xt_apply_of_mul_inv_mem w _ y h, Pi.sub_apply, hx ⟨y, hy⟩, this, Pi.one_apply, Pi.smul_apply]
      simp
    · simp [xt, h]
  have t1 := hB.wt 2 0 φ (Submodule.subset_span hφ) _ hP hx ⟨w, hw⟩
  have t2 : T 1 w = 0 := hB.one w
  rw [e, hL _ h1 _ h2, FirstOrderJetsCompleteCurves.U.killsQuotientFunctions_holds_atEveryPrime p H0 F ρ hC T hT M hM.1 hM.2.1 _ (SenOperatorOnFunctions.OrderOneCase.extendByZero_one_mul_left p M w)]
  simp only [Int.cast_zero, zero_mul] at t1
  simp [t1, t2]

end

end AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators

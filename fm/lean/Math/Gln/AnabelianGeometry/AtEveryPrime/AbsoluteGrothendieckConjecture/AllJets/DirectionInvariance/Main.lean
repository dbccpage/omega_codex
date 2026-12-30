import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionInvariance.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.DirectionInvariance.DerivativeCommutes

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree Dat co)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon MemKerAbelianisationModPow Frame CtxAtEveryPrime)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient OneAtEveryPrime O3AtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

theorem directionFixedByOpenGroup_of_senOperatorWeightFacts_atEveryPrime (hTS : SemisimplePartExists) (hTO : SenOperatorWeightFactsAtEveryPrime p) (hUN : AuxiliaryLinearStatementAtEveryPrime p) : DirectionFixedByOpenGroupAtEveryPrime p := by
  rintro B c T hSt l hl V hV hHY φ hφ
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hT := hSt.2
  have hTl := hTO B c T hSt V hV.1
  obtain ⟨hVn, hVo, hNV⟩ := id hV.1
  obtain ⟨H1, h1o, h1⟩ := exists_open_commute_inertiaFunctionConj_atEveryPrime hC hT hVn hVo 3
  obtain ⟨H2, h2o, h20, h2⟩ := FirstOrderJetsCompleteCurves.U.galois_stableUnderOpenSubgroup_holds_atEveryPrime p B.H0 c.F c.ρ hC V hVn hVo
  obtain ⟨H3, R, x, w, hF⟩ := FirstOrderJetsCompleteCurves.U.frameExists_holds_atEveryPrime p B.H0 c.F c.ρ hC V hVn hVo
  obtain ⟨H4, h4o, -, h4⟩ := hφ.1
  obtain ⟨hP1, P, -, hP⟩ := FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim_atEveryPrime p B.H0 c.F c.ρ hC T hT V hVn hVo 4
  have hPm : ∀ f, f ∈ P ↔ f ∈ Pol p V 4 := fun f => by rw [← hP]; rfl
  refine ⟨H1 ⊓ H2 ⊓ (H3 ⊓ H4), SenOperatorOnFunctions.FiniteFunctionAlgebra.alg_open_inf p (SenOperatorOnFunctions.FiniteFunctionAlgebra.alg_open_inf p h1o h2o)
    (SenOperatorOnFunctions.FiniteFunctionAlgebra.alg_open_inf p hF.1 h4o), ?_⟩
  rintro σ ⟨⟨s1, s2⟩, s3, s4⟩ m hm
  set σ0 : B.H0 := ⟨σ, h20 s2⟩ with hσ0
  have hac : ∀ y, ac p c.ρ σ y = c.ρ σ0 y := fun y => by simp [ac, σ0, h20 s2]
  have hN : ∀ (τ : B.H0), ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), c.ρ τ r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F) := fun τ r hr =>
    (c.pr_ker _).1 (by rw [c.pr_eq, (c.pr_ker r).2 hr, map_one])
  have hK := hF.2.2.1 σ0 s3
  have hlV := hl V hV.1
  have hκ : SupportedInBidegrees p c.ρ V {d | d.1 + d.2 = 1} (l - inertiaTwistedForm (ac p c.ρ) σ l) := by
    refine ⟨fun m hm => ?_, fun d hd m hm => ?_⟩
    · show l m - σ • l _ = 0
      rw [hlV.1 m hm, hlV.1 _ fun v hv => by rw [inertiaFunctionConj_apply, hac, hm _ ((hK v).2 hv), map_zero], padicInertiaSubgroup_smul_zero₂, sub_zero]
    · have hd' : ∀ d' ∈ ({d} : Set (ℕ × ℕ)), d' ∉ ({(1, 0)} : Set (ℕ × ℕ)) := by
        rintro _ rfl rfl
        exact hd rfl
      have hq : (fun v : V => m v) ∈ BidegreeSpan p c.ρ V {d} := Submodule.subset_span ⟨d, rfl, hm⟩
      show l m - σ • l _ = 0
      rw [form_eq_zero_of_supportedInBidegrees_disjoint hlV hd' hq, form_eq_zero_of_supportedInBidegrees_disjoint hlV hd' (inertiaAction_mem_QQ hF s3 hq), padicInertiaSubgroup_smul_zero₂, sub_zero]
  have hTs : ∀ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 3 1), SemisimplePart T (inertiaFunctionConj (ac p c.ρ) σ f) = inertiaFunctionConj (ac p c.ρ) σ (SemisimplePart T f) := fun f hf => by
    have := hTl.memSpanWeights 3 1 f hf
    clear hf
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain ⟨he, k, -, -, hk⟩ := he
      have hs : ∀ f, inertiaFunctionConj (ac p c.ρ) σ ((k : ℂ_[p]) • f) = (k : ℂ_[p]) • inertiaFunctionConj (ac p c.ρ) σ f := fun f => by
        rw [inertiaFunctionConj_smul, map_natCast]
      rw [hTS _ _ T _ _ hk, hs, hTS _ _ T _ _ (map_mem_maxGenEigenspace_of_commute_on T _ P (fun f hf => (hPm _).2 (hP1 f ((hPm f).1 hf)).2.1)
        (fun f hf => h1 σ s1 f ((hPm f).1 hf)) _ hs ((hPm e).2 (hTl.st 3 1 e he).2.1) hk)]
    | zero => simp only [map_zero]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul t a _ ha => simp only [map_smul, inertiaFunctionConj_smul, ha]
  have h0 := hUN B c V V hV hV.1 le_rfl 1 _ hκ (fun f hf z hz => by
    have hz' : c.ρ σ0⁻¹ z ∈ AbelianisationKernel p V := action_mem_abelianisationKernel σ0⁻¹
      (hC.1.2.2.2.2.1.comp (Continuous.prodMk continuous_const continuous_id))
      (hF.2.2.1 σ0⁻¹ (H3.inv_mem s3)) (hN _) hz
    have ez : c.ρ σ0 (c.ρ σ0⁻¹ z) = z := by simp
    generalize c.ρ σ0⁻¹ z = y at hz' ez
    have hS : inertiaFunctionConj (ac p c.ρ) σ f ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow 3 1) := ⟨h2 _ σ s2 f hf.1, fun u r hr => by
      rw [inertiaFunctionConj_apply, inertiaFunctionConj_apply, hac, hac, map_mul, hf.2 _ _ (hN σ0 r hr)]⟩
    have a := hHY f hf z hz
    have b := hHY _ hS y hz'
    simp only [CorrectedNilpotentPart, LinearMap.sub_apply, Pi.sub_apply] at a b
    rw [h1 σ s1 f (hTl.st 3 1 f hf).2.1, hTs f hf, inertiaFunctionConj_apply, inertiaFunctionConj_apply, hac, ez, ← map_sub, sub_eq_zero.1 a,
      sub_eq_zero] at b
    have e : DifferenceContractionEnd l (inertiaFunctionConj (ac p c.ρ) σ f) y = l (inertiaFunctionConj (ac p c.ρ) σ fun w => f (w * z) - f w) :=
      congrArg l (funext fun u => by simp only [inertiaFunctionConj_apply, hac, map_mul, ez, map_sub])
    show DifferenceContractionEnd l f z - σ • l (inertiaFunctionConj (ac p c.ρ) σ fun w => f (w * z) - f w) = 0
    rw [← e, ← b, smul_inertiaInvRingHom, sub_self]) m
    ⟨[φ], [], rfl, rfl, by simpa using hφ, by simp, by funext v; simp [hm]⟩
  have e : l (inertiaFunctionConj (ac p c.ρ) σ m) = l m := by
    rw [← sub_eq_zero, ← map_sub]
    refine hlV.1 _ fun v hv => ?_
    have := h4.2 σ0 s4 ⟨v, hv⟩ ((hK v).2 hv)
    simp only [zpow_zero, Units.val_one, map_one, one_mul] at this
    rw [Pi.sub_apply, inertiaFunctionConj_apply, hac, hm ⟨_, (hK v).2 hv⟩, this, inertiaInvRingHom_smul, hm ⟨v, hv⟩, sub_self]
  have h5 : l m - σ • l (inertiaFunctionConj (ac p c.ρ) σ m) = 0 := h0
  rw [e] at h5
  exact (sub_eq_zero.1 h5).symm

end

end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance

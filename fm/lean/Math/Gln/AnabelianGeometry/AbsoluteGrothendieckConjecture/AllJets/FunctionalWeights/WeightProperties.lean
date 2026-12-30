import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.Weights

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
open AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule (boundedExponents translationDifferenceCombination)

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem semisimplePart_mem_and_vanishes_on (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hA : TlA p ρ T V) (j b : ℕ) (C : Set F)
    (hZ : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), (∀ z ∈ C, f z = 0) → ∀ z ∈ C, T f z = 0) (f : F → ℂ_[p])
    (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) (h0 : ∀ z ∈ C, f z = 0) :
    SemisimplePart T f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) ∧ ∀ z ∈ C, SemisimplePart T f z = 0 := by
  obtain ⟨S, hfin, hSS⟩ := hA.sub j b
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) := fun g => by rw [← hSS]; rfl
  have : FiniteDimensional ℂ_[p] (S ⊓ functionsVanishingOn₂ p C : Submodule ℂ_[p] (F → ℂ_[p])) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have h := le_of_forall_maxGenEigenspace_mem T (S ⊓ functionsVanishingOn₂ p C) ((S ⊓ functionsVanishingOn₂ p C).comap (SemisimplePart T))
    (fun g hg => ⟨(mem _).2 (hA.st j b g ((mem g).1 hg.1)).1, hZ g ((mem g).1 hg.1) hg.2⟩)
    (fun k e he hk => by
      rw [Submodule.mem_comap, hS k e hk]
      exact Submodule.smul_mem _ k he) (x := f) ⟨(mem f).2 hf, h0⟩
  exact ⟨(mem _).1 h.1, h.2⟩

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem sub_semisimplePart_apply_comm (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hA : TlA p ρ T V) (j b : ℕ) (L : Module.End ℂ_[p] (F → ℂ_[p])) (a : ℂ_[p])
    (hL : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), L (T f) = T (L f) + a • L f) (f : F → ℂ_[p]) (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) :
    (T - SemisimplePart T) (L f) = L ((T - SemisimplePart T) f) := by
  obtain ⟨S, hfin, hSS⟩ := hA.sub j b
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) := fun g => by rw [← hSS]; rfl
  have h := le_of_forall_maxGenEigenspace_mem T S (LinearMap.ker ((T - SemisimplePart T) * L - L * (T - SemisimplePart T)))
    (fun g hg => (mem _).2 (hA.st j b g ((mem g).1 hg)).1)
    (fun k e he hk => by
      have h1 := mem_maxGenEigenspace_sub_of_shift p _ (fun f hf c => sub_smul_mem_quotientBidegreeFunctionals p hA j b (hA.st j b f hf).1 hf c) L a hL k ((mem e).1 he) hk
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hS k e hk, hS _ _ h1, map_sub, map_smul,
        hL e ((mem e).1 he), sub_smul]
      abel) ((mem f).2 hf)
  exact sub_eq_zero.1 h

variable (hS : IsSemisimplePart₂ T (SemisimplePart T)) (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
  (hA : TlA p ρ T V)
include hS hC hT hV hVo hA

theorem nilpotentPart_leftAction_comm (j : ℕ) (f : F → ℂ_[p]) (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j)) (κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hκ : Sup V κ) : (T - SemisimplePart T) (DifferenceContractionEnd κ f) = DifferenceContractionEnd κ ((T - SemisimplePart T) f) := by
  obtain ⟨H, R, x, w, hFr⟩ := frameExists_holds p H0 F ρ hC V hV hVo
  choose c hc using fun s => SenOperatorOnFunctions.SenLeibnizRule.exists_sum_eval_eq_coeff p (boundedExponents R j) x hFr.2.2.2.2.2.1 s
  have hf' : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j j) := by rwa [dg_self_eq_dj]
  have hN := sub_smul_mem_quotientBidegreeFunctionals p hA j j (hA.st j j f hf').1 (semisimplePart_mem_and_vanishes_on hS hA j j ∅ (by simp) f hf' (by simp)).1 1
  rw [one_smul, ← LinearMap.sub_apply, dg_self_eq_dj] at hN
  rw [leftAction_eq_sum_translationDifferenceCombination j c hc hFr hκ hf.1, leftAction_eq_sum_translationDifferenceCombination j c hc hFr hκ hN.1, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, sub_semisimplePart_apply_comm hS hA j j (translationDifferenceCombination p (c s)) ((exponentBidegree w s).2 : ℂ_[p]) (fun g hg =>
    translationDifferenceCombination_senOperator j c hc hC hT hV hVo hFr (sk_DG_subset_sk_DJ p j j hg).1 (sk_DG_subset_sk_DJ p j j (hA.st j j g hg).1).1 s hs) f hf']

omit hS in
theorem restrict_mem_weightSpace_of_maxGenEigenspace (k : ℕ) (f : F → ℂ_[p]) (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow 1)) (hk : f ∈ T.maxGenEigenspace (k : ℂ_[p])) :
    (fun v : V => f v) ∈ WeightHomSpan p ρ V k := by
  have hf' : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1) := by rwa [dg_self_eq_dj]
  obtain ⟨S, -, hSS⟩ := hA.sub 1 1
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 1) := fun g => by rw [← hSS]; rfl
  have h := (sub_smul_mem_of_fallingFactorial_mem_of_nilpotent T k (S ⊓ T.maxGenEigenspace (k : ℂ_[p])) (functionsVanishingOn₂ p (V : Set F))
    (fun g hg => ⟨(mem _).2 (hA.st 1 1 g ((mem g).1 hg.1)).1,
      Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) _ hg.2⟩)
    (fun g hg => (Module.End.mem_maxGenEigenspace _ _ _).1 hg.2)
    (fun g hg hz => by
      obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing hC hVo
      exact derivative_eq_zero_on_stable_set hC.1.1 hT (finiteFunction_of_mem_polynomial hC hT hV hVo (hA.st 1 1 g ((mem g).1 hg.1)).2.1) hKo hK hz) 2).1 f
    ⟨(mem f).2 hf', hk⟩ fun z hz => by simpa [PP] using derivative_sq_sub_derivative_eq_zero hC hT hV hVo hA hf' ⟨z, hz⟩
  refine mem_weightHomSpan_of_derivative_eq hC hT hV hVo (restrict_mem_Hm_of_mem_SK hf) (finiteFunction_of_mem_polynomial hC hT hV hVo (hA.st 1 1 f hf').2.1) (fun _ => rfl) fun v => ?_
  have := h v v.2
  rw [Pi.sub_apply, sub_eq_zero] at this
  simpa using this

theorem weightProperties_holds : DerivativeWeightProps p ρ T V where
  toTlA := hA
  semisimplePartMem j b f hf := (semisimplePart_mem_and_vanishes_on hS hA j b ∅ (by simp) f hf (by simp)).1
  memSpanWeights j b f hf := by
    obtain ⟨S, hfin, hSS⟩ := hA.sub j b
    have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b) := fun g => by rw [← hSS]; rfl
    refine le_of_forall_maxGenEigenspace_mem T S _ (fun g hg => (mem _).2 (hA.st j b g ((mem g).1 hg)).1) (fun k e he hk => ?_) ((mem f).2 hf)
    by_cases h0 : e = 0
    · rw [h0]; exact zero_mem _
    · obtain ⟨n, h1, h2, rfl⟩ := exists_eigenvalue_eq_natCast_le_bounds hC hT hV hVo hA j b k e ((mem e).1 he) hk h0
      exact Submodule.subset_span ⟨(mem e).1 he, n, h1, h2, hk⟩
  low := mem_quotientBidegreeFunctionals_succ_of_maxGenEigenspace hC hT hV hVo hA
  lin j f hf := ⟨fun w hw => nilpotentPart_leftAction_comm hS hC hT hV hVo hA j f hf (LinearMap.proj w) fun m hm => hm w hw,
    nilpotentPart_leftAction_comm hS hC hT hV hVo hA j f hf⟩
  locs j f hf V0 h0 hN := by
    rw [← dg_self_eq_dj] at hf
    exact ⟨fun h => (semisimplePart_mem_and_vanishes_on hS hA j j V0 (fun g hg => (hA.loc _ g (hA.st j j g hg).2.1 V0 h0 hN).1) f hf h).2,
      fun h => (semisimplePart_mem_and_vanishes_on hS hA j j _ (fun g hg => (hA.loc _ g (hA.st j j g hg).2.1 V0 h0 hN).2) f hf h).2⟩
  hom := restrict_mem_weightSpace_of_maxGenEigenspace hC hT hV hVo hA

omit hS hC hT hV hVo hA in
theorem senOperatorWeightFacts_of_prime (p : ℕ) [Fact p.Prime] (hS : SemisimplePartExists) : SenOperatorWeightFacts p := fun B c T hT V hV =>
  weightProperties_holds (hS _ _ T) (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c) hT.2 hV.1 hV.2.1 (senOperatorBasicFacts_of_prime p B c T hT V hV)

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights

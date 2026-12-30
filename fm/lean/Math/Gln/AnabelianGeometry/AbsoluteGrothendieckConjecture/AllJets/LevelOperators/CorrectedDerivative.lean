import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.LevelStability

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {k : ℕ} {D : Set (ℕ × ℕ)}
set_option linter.unusedSectionVars false
variable {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {j b : ℕ}

theorem correctedDerivative_mem_levelFunctionalsSubmodule (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) : ∀ f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b), (T - DifferenceContractionEnd l) f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b) := fun _ hf =>
  Submodule.sub_mem _ (derivative_mem_level₂ hC hV hT hf) (lf_mem_lev hC hV hM (finite_boundedBidegrees j b) hl hf)

theorem level_mul_sub_eq_conj_of_mem_abelianisationKernel {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) {z w : F} (hz : z ∈ AbelianisationKernel p V) (hw : w ∈ V) :
    f (w * z) - f w = f (w * z * w⁻¹) := by
  have := level_mul_of_mem_abelianisationKernel hf (conj_mem_abelianisationKernel p hz hw) w
  rw [inv_mul_cancel_right] at this
  linear_combination this

theorem sub_lf_mem_level_inf_vanishing (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) : ∀ f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b) ⊓ functionsVanishingOn₂ p (AbelianisationKernel p V),
      (T - DifferenceContractionEnd l) f ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b) ⊓ functionsVanishingOn₂ p (AbelianisationKernel p V) := fun f hf =>
  ⟨correctedDerivative_mem_levelFunctionalsSubmodule hC hV hM hT hl f hf.1, Submodule.sub_mem _
    ((hT.loc _ f (hT.st j b f (mem_quotientBidegreeFunctionals_of_mem_level hC hV hf.1)).2.1 V hV.2.1 hV.2.2).2 hf.2) fun _ hz => hl _ fun _ hw =>
      (level_mul_sub_eq_conj_of_mem_abelianisationKernel hf.1 hz (st_M_le p V k hw)).trans (hf.2 _ (conj_mem_abelianisationKernel p hz (st_M_le p V k hw)))⟩

theorem intertwines_PP_modulo_subspace {K N : Type} [Field K] [AddCommGroup N] [Module K N] (A A' c : Module.End K N) (E Z : Submodule K N)
    (hA : ∀ g ∈ E, A g ∈ E) (hA' : ∀ g ∈ E, A' g ∈ E) (hc : ∀ g ∈ E, c g ∈ E) (hZ : ∀ g ∈ E ⊓ Z, A g ∈ E ⊓ Z)
    (h : ∀ g ∈ E, c (A' g) - A (c g) ∈ Z) (n : ℕ) : ∀ g ∈ E, c (PP A' n g) - PP A n (c g) ∈ Z := by
  induction n with
  | zero => intro g _; simp [PP]
  | succ n ih =>
    intro g hg
    have m1 := pp_mem_of_invariant A' E hA' n g hg
    have m2 : c (PP A' n g) - PP A n (c g) ∈ E ⊓ Z :=
      ⟨E.sub_mem (hc _ m1) (pp_mem_of_invariant A E hA n _ (hc g hg)), ih g hg⟩
    have := Z.sub_mem (Z.add_mem (h _ m1) (hZ _ m2).2) (nsmul_mem m2.2 n)
    convert this using 1
    simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.natCast_apply, map_sub, map_nsmul, smul_sub]
    abel

theorem fallingFactorial_sub_three {K N : Type} [Field K] [AddCommGroup N] [Module K N] (A e : Module.End K N) (E : Submodule K N)
    (hA : ∀ g ∈ E, A g ∈ E) (he : ∀ g ∈ E, e g ∈ E) (h1 : ∀ g ∈ E, e (A g) = A (e g) + e g)
    (h2 : ∀ g ∈ E, e (e g) = 0) (f : N) (hf : f ∈ E) : PP (A - e) 3 f = PP A 3 f - 3 • PP A 2 (e f) := by
  have a1 := h1 f hf
  have a2 := h1 _ (hA f hf)
  have a3 := h1 _ (he f hf)
  have b1 := h2 f hf
  simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.natCast_apply, Module.End.one_apply, map_sub,
    map_add, map_nsmul, zero_smul, sub_zero, one_smul, a1, a2, a3, b1, map_zero]
  abel

def conjPrecomp (w : F) : Module.End ℂ_[p] (F → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] fun y => w * y * w⁻¹

theorem conjPrecomp_leftAction (hV : IsOpenNormalOverN V) (hl : Sup (st_M p V k) l) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) {w : F} (hw : w ∈ V) :
    conjPrecomp w (DifferenceContractionEnd l f) = DifferenceContractionEnd l (conjPrecomp w f) := by
  funext z
  show l (fun u => f (u * (w * z * w⁻¹)) - f u) = l fun u => f (w * (u * z) * w⁻¹) - f (w * u * w⁻¹)
  rw [← sub_eq_zero, ← map_sub]
  refine hl _ fun u hu => ?_
  obtain ⟨h, hh, e⟩ := hf.2.2.2 (w * z * w⁻¹)
  have e1 := e ⟨u, st_M_le p V k hu⟩ hu
  have e2 := e (⟨w, hw⟩ * ⟨u, st_M_le p V k hu⟩ * ⟨w, hw⟩⁻¹) ((FirstOrderJetsCompleteCurves.InductionSteps.st_M_normal p V hV.1 k).conj_mem u hu w)
  rw [apply_conj_of_mem_QQ hh] at e2
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left] at e1 e2
  simp only [Pi.sub_apply, mul_assoc]
  linear_combination e1 - e2

theorem leftAction_commutator_and_lowers_level (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) {a : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (ha : SupportedInBidegrees p ρ (st_M p V k) {(0, 1)} a) :
    (∀ g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b), DifferenceContractionEnd a ((T - DifferenceContractionEnd l) g) = (T - DifferenceContractionEnd l) (DifferenceContractionEnd a g) + DifferenceContractionEnd a g) ∧
      (∀ g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j 1), DifferenceContractionEnd a g = 0) ∧ ∀ g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j 2), DifferenceContractionEnd a g ∈ levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j 1) := by
  refine ⟨fun g hg => ?_, fun g hg => leftAction_eq_zero_of_level_of_disjoint ha.1 (supportedInBidegrees_of_le hC hV (st_M_le p V k) ha) ?_ hg, fun g hg =>
    mem_level_one_of_mem_level_two hC hV hM (lf_mem_lev hC hV hM (finite_boundedBidegrees j 2) ha.1 hg)
      (((hT.st j 2 g (mem_quotientBidegreeFunctionals_of_mem_level hC hV hg)).2.2.2 0 a (supportedInBidegrees_mono p ρ ha fun _ _ => Nat.zero_le _)).2 1
        (supportedInBidegrees_mono p ρ ha (by rintro _ rfl; exact Nat.le_refl 1)))⟩
  · have hs := mem_quotientBidegreeFunctionals_of_mem_level hC hV hg
    have h1 := hT.functionalCondition j g (sk_DG_subset_sk_DJ p j b hs).1 a ha.1
    obtain ⟨c, hc⟩ := exists_leftAction_eq_sum_translate (ρ := ρ) hC hM (finite_boundedBidegrees j b) hl
    have h2 : DifferenceContractionEnd a (DifferenceContractionEnd l g) = DifferenceContractionEnd l (DifferenceContractionEnd a g) := by
      rw [hc g hs, hc _ (mem_quotientBidegreeFunctionals_of_mem_level hC hV (lf_mem_lev hC hV hM (finite_boundedBidegrees j b) ha.1 hg)), map_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [map_smul, h1.1 w w.2]
    simp only [LinearMap.sub_apply, map_sub, h2, h1.2 1 (supportedInBidegrees_mono p ρ ha (by rintro _ rfl; rfl)), Nat.cast_one, one_smul]
    abel
  · rintro d hd rfl
    exact lt_irrefl _ hd.2

theorem derivative_extend_weight_zero_hom_eq_zero (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T)
    (hρ : ∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) (hV : IsOpenNormalOverN V) {M : Subgroup F}
    (hM : IsOpenNormalOverN M) (hle : M ≤ V) {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomsKillingCusps p ρ V 0) {w : F} (hw : w ∈ V) :
    T (xt p M w fun v : M => φ ⟨v, hle v.2⟩) w = 0 := by
  have hB := InnerNilpotentPart.DerivativeBasics.derivative_basic_properties_of_openNormal hC hT hρ hV.1 hV.2.1 hV.2.2
  obtain ⟨⟨A, hA⟩, -, hL⟩ := SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds p hC.1.1 F (ac p ρ) T hT
  have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (ac p ρ) := fun g => by rw [← hA]; rfl
  have hH := mem_hm_of_mem_hw p ρ hφ
  have hP := (hB.ext φ hH).1
  have hx : ∀ v : V, xt p V 1 φ v = φ v := fun v => by simp [xt]
  have h1 := (extend_list_prod_mem_and_apply_eq_zero hC hT hM.1 hM.2.1 w [] (by simp)).1
  rw [List.prod_nil] at h1
  have h2 := (hm _).1 (A.sub_mem ((hm _).2 ((FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim p H0 F ρ hC T hT V hV.1 hV.2.1 2).1 _ hP).1)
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
  rw [e, hL _ h1 _ h2, FirstOrderJetsCompleteCurves.U.killsQuotientFunctions_holds p H0 F ρ hC T hT M hM.1 hM.2.1 _ (SenOperatorOnFunctions.OrderOneCase.extendByZero_one_mul_left p M w)]
  simp only [Int.cast_zero, zero_mul] at t1
  simp [t1, t2]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators

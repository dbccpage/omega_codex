import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.OperatorsFromBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Conjugation.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Generators.LevelBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.CorrectedDerivative

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) {T : Module.End ℂ_[p] (c.F → ℂ_[p])}
  {l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {V : Subgroup c.F}

theorem exists_form_conjPrecomp_correctedDerivative_sub_mem_atEveryPrime (hS : IsOneCuspSenDerivativeAtEveryPrime p c T) (hV : IsOpenNormalOverN V) {k : ℕ} (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p c.ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) {w : c.F} (hw : w ∈ V) :
    ∃ a : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], SupportedInBidegrees p c.ρ (st_M p V k) {(0, 1)} a ∧ ∀ j b : ℕ,
      ∀ g ∈ levelFunctionalsSubmodule c.ρ V k (TotalAndWeightOneDegreeBelow j b), conjPrecomp w ((T - DifferenceContractionEnd l - DifferenceContractionEnd a) g) - (T - DifferenceContractionEnd l) (conjPrecomp w g) ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) := by
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  obtain ⟨a, ha, ha0, hcj⟩ := conjugationShiftsByDirection_holds_atEveryPrime p B c T hS _ hM w
  obtain ⟨a', h1, h2⟩ := exists_form_bidegree_part p hT (0, 1) a ha
  have h3 : SupportedInBidegrees p c.ρ V ∅ (a - a') := by
    refine ⟨fun m hm => ?_, fun d _ m hm => ?_⟩
    · have : ∀ v ∈ st_M p V k, m v = 0 := fun v hv => hm v (st_M_le p V k hv)
      rw [LinearMap.sub_apply, ha.1 m this, h1.1 m this, sub_zero]
    · have hm' := monomial_restrict_mem_monomials_atEveryPrime hC hV (st_M_le p V k) hm
      rw [LinearMap.sub_apply, sub_eq_zero]
      by_cases e : d = (1, 0)
      · subst e
        rw [h1.2 _ (by simp) m hm']
        obtain ⟨l0, l1, e0, e1, m0, -, e⟩ := hm
        obtain ⟨φ, rfl⟩ := List.length_eq_one_iff.1 e0
        obtain rfl := List.length_eq_zero_iff.1 e1
        have hφ := m0 φ (by simp)
        have hH := mem_hm_of_mem_hw p c.ρ hφ
        rw [ha0 (fun v => φ ⟨v, st_M_le p V k v.2⟩) ⟨⟨hH.1.1.comp (continuous_subtype_val.subtype_mk _),
          fun u v => hH.1.2 ⟨u, st_M_le p V k u.2⟩ ⟨v, st_M_le p V k v.2⟩⟩, fun r hr => hH.2 _ hr⟩ m fun v => by
            simpa using congrFun e ⟨v, st_M_le p V k v.2⟩]
        exact derivative_extend_weight_zero_hom_eq_zero_atEveryPrime hC hS.2 (InnerNilpotentPart.DerivativeBasics.galoisAction_mem_cuspNormalSubgroup_atEveryPrime c) hV hM _ hφ hw
      · refine h2 {d} ?_ m (Submodule.subset_span ⟨d, rfl, hm'⟩)
        rintro _ rfl (h | h)
        · exact absurd h e
        · exact h
  refine ⟨a', h1, fun j b g hg z hz => ?_⟩
  have h4 : DifferenceContractionEnd a g (w * z * w⁻¹) - DifferenceContractionEnd a' g (w * z * w⁻¹) = 0 := congrFun (leftAction_eq_zero_of_level_of_disjoint (κ := a - a')
    (fun m hm => by rw [LinearMap.sub_apply, ha.1 m hm, h1.1 m hm, sub_zero]) h3 (fun _ _ h => h) hg) _
  have h5 := (hcj j b g (mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV hg)).2 V hV (fun z hz => ⟨abelianisationKernel_mem_level hz, level_mul_of_mem_abelianisationKernel hg hz⟩) z hz
  have h6 : DifferenceContractionEnd l g (w * z * w⁻¹) = DifferenceContractionEnd l (conjPrecomp w g) z := congrFun (conjPrecomp_leftAction hV hl hg hw) z
  show T g (w * z * w⁻¹) - DifferenceContractionEnd l g (w * z * w⁻¹) - DifferenceContractionEnd a' g (w * z * w⁻¹) -
    (T (fun y => g (w * y * w⁻¹)) z - DifferenceContractionEnd l (conjPrecomp w g) z) = 0
  linear_combination h5 - h6 + h4

theorem opr_PP_sub_lf_atEveryPrime (hTO : SenOperatorWeightFactsAtEveryPrime p) (hS : IsOneCuspSenDerivativeAtEveryPrime p c T) (hl : IsLam p c.ρ l) (hV : IsOpenNormalOverN V) (n b : ℕ)
    (hbd : ∀ j : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ f ∈ Lev p c.ρ V k (TotalAndWeightOneDegreeBelow j b), ∀ C' : ℝ, (∀ y : c.F, ‖f y‖ ≤ C') →
      ∀ z ∈ AbelianisationKernel p V, ‖PP (T - DifferenceContractionEnd l) n f z‖ ≤ C * (p : ℝ) ^ (n * k) * C')
    (he : ∀ (j k : ℕ) (a : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), SupportedInBidegrees p c.ρ (st_M p V k) {(0, 1)} a →
      ∀ f ∈ Lev p c.ρ V k (TotalAndWeightOneDegreeBelow j b), PP (T - DifferenceContractionEnd l) n f - PP (T - DifferenceContractionEnd l - DifferenceContractionEnd a) n f ∈ functionsVanishingOn₂ p (AbelianisationKernel p V)) :
    IsFiniteOrderOperator p c.ρ V n b (PP (T - DifferenceContractionEnd l) n) := by
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hM := (GeneratorDifferences.functionNormBound_allJets_holds_atEveryPrime p B c T hS V hV).1
  have hT := fun k => (hTO B c T hS _ (hM k)).toTlA
  have hs := fun k => (hl _ (hM k)).1
  have hA := fun j k => correctedDerivative_mem_levelFunctionalsSubmodule_atEveryPrime (j := j) (b := b) hC hV (hM k) (hT k) (hs k)
  have hZ := fun j k => sub_lf_mem_level_inf_vanishing_atEveryPrime (j := j) (b := b) hC hV (hM k) (hT k) (hs k)
  refine ⟨hbd, fun j k f hf w hw z hz => ?_, fun j k f hf => ?_,
    fun j k f hf h0 => (pp_mem_of_invariant _ _ (hZ j k) n f ⟨hf, h0⟩).2⟩
  · obtain ⟨a, ha, h⟩ := exists_form_conjPrecomp_correctedDerivative_sub_mem_atEveryPrime c hS hV (hM k) (hT k) (hs k) hw
    have h1 := intertwines_PP_modulo_subspace (T - DifferenceContractionEnd l) (T - DifferenceContractionEnd l - DifferenceContractionEnd a) (conjPrecomp w) _ _ (hA j k) (fun g hg => Submodule.sub_mem _ (hA j k g hg)
      (lf_mem_lev_atEveryPrime hC hV (hM k) (finite_boundedBidegrees j b) ha.1 hg)) (fun g hg => conj_mem_level₂ hV hg hw) (hZ j k) (h j b) n f hf z hz
    have h2 := (pp_mem_of_invariant _ _ (hZ j k) n (tr w f - conjPrecomp w f) ⟨Submodule.sub_mem _ (translate_mem_level hV hf hw) (conj_mem_level₂ hV hf hw),
      fun y hy => sub_eq_zero.2 (level_mul_sub_eq_conj_of_mem_abelianisationKernel hf hy hw)⟩).2 z hz
    have h3 := he j k a ha f hf _ (conj_mem_abelianisationKernel p hz hw)
    have h4 : conjPrecomp w (PP (T - DifferenceContractionEnd l - DifferenceContractionEnd a) n f) z = PP (T - DifferenceContractionEnd l - DifferenceContractionEnd a) n f (w * z * w⁻¹) := rfl
    simp only [map_sub, Pi.sub_apply] at h1 h2 h3
    linear_combination h2 - h1 - h3 + h4
  · have h := pp_mem_of_invariant _ _ (hA j k) n f hf
    exact ⟨h.1.continuousOn, fun z hz z' _ => level_mul_of_mem_abelianisationKernel h hz z', fun r hr => by
      rw [← one_mul r, h.2.2.1 1 r hr, h.2.1]⟩

theorem isFiniteOrderOperator_fallingFactorial_two_three_atEveryPrime (hTO : SenOperatorWeightFactsAtEveryPrime p) (hS : IsOneCuspSenDerivativeAtEveryPrime p c T) (hl : IsLam p c.ρ l) (hV : IsOpenNormalOverN V)
    (hbd : ∀ n b j : ℕ, ∃ C : ℝ, ∀ k : ℕ, ∀ f ∈ Lev p c.ρ V k (TotalAndWeightOneDegreeBelow j b), ∀ C' : ℝ, (∀ y : c.F, ‖f y‖ ≤ C') →
      ∀ z ∈ AbelianisationKernel p V, ‖PP (T - DifferenceContractionEnd l) n f z‖ ≤ C * (p : ℝ) ^ (n * k) * C') :
    IsFiniteOrderOperator p c.ρ V 2 1 (PP (T - DifferenceContractionEnd l) 2) ∧
      ((∀ j : ℕ, Van p c.ρ V j 1 (PP (T - DifferenceContractionEnd l) 2)) → IsFiniteOrderOperator p c.ρ V 3 2 (PP (T - DifferenceContractionEnd l) 3)) := by
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hM := (GeneratorDifferences.functionNormBound_allJets_holds_atEveryPrime p B c T hS V hV).1
  have hT := fun k => (hTO B c T hS _ (hM k)).toTlA
  have hs := fun k => (hl _ (hM k)).1
  refine ⟨opr_PP_sub_lf_atEveryPrime c hTO hS hl hV 2 1 (hbd 2 1) fun j k a ha f hf => ?_,
    fun hvan => opr_PP_sub_lf_atEveryPrime c hTO hS hl hV 3 2 (hbd 3 2) fun j k a ha f hf => ?_⟩
  · have hA := correctedDerivative_mem_levelFunctionalsSubmodule_atEveryPrime (j := j) (b := 1) hC hV (hM k) (hT k) (hs k)
    have h0 := (leftAction_commutator_and_lowers_level_atEveryPrime (j := j) (b := 1) hC hV (hM k) (hT k) (hs k) ha).2.1
    exact intertwines_PP_modulo_subspace (T - DifferenceContractionEnd l - DifferenceContractionEnd a) (T - DifferenceContractionEnd l) LinearMap.id (levelFunctionalsSubmodule c.ρ V k (TotalAndWeightOneDegreeBelow j 1)) ⊥
      (fun g hg => by rw [LinearMap.sub_apply _ (DifferenceContractionEnd a), h0 g hg, sub_zero]; exact hA g hg) hA (fun g hg => hg)
      (fun g hg => by rw [(Submodule.mem_bot _).1 hg.2, map_zero]; exact Submodule.zero_mem _)
      (fun g hg => by simp [h0 g hg]) 2 f hf |> fun h => ((Submodule.mem_bot _).1 h : _ - _ = _) ▸ Submodule.zero_mem _
  · obtain ⟨e1, e2, e3⟩ := leftAction_commutator_and_lowers_level_atEveryPrime (j := j) (b := 2) hC hV (hM k) (hT k) (hs k) ha
    rw [fallingFactorial_sub_three (T - DifferenceContractionEnd l) (DifferenceContractionEnd a) (levelFunctionalsSubmodule c.ρ V k (TotalAndWeightOneDegreeBelow j 2)) (correctedDerivative_mem_levelFunctionalsSubmodule_atEveryPrime hC hV (hM k) (hT k) (hs k))
      (fun g hg => lf_mem_lev_atEveryPrime hC hV (hM k) (finite_boundedBidegrees j 2) ha.1 hg) e1 (fun g hg => e2 _ (e3 g hg)) f hf, sub_sub_cancel]
    exact nsmul_mem (show _ ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) from hvan j k _ (e3 f hf)) 3

end

end AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators

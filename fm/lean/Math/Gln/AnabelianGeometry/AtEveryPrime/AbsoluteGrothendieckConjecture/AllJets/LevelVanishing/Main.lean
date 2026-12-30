import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelVanishing.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Generators.LevelBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.LevelStability

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem fallingFactorial_correctedDerivative_mem_level_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) {k : ℕ} (hM : IsOpenNormalOverN (st_M p V k)) (hT : TlA p ρ T (st_M p V k))
    (hl : Sup (st_M p V k) l) {j b : ℕ} (n : ℕ) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b)) :
    PP (T - DifferenceContractionEnd l) n f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow j b) :=
  pp_mem_of_invariant (T - DifferenceContractionEnd l) (levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b))
    (fun _ hg => (levelFunctionalsSubmodule ρ V k (TotalAndWeightOneDegreeBelow j b)).sub_mem (derivative_mem_level₂_atEveryPrime hC hV hT hg) (lf_mem_lev_atEveryPrime hC hV hM (finite_boundedBidegrees j b) hl hg)) n f hf
variable (p)

theorem vanishingOnLevels_of_senOperatorWeightFacts_atEveryPrime (hS : SemisimplePartExists) (hT : SenOperatorWeightFactsAtEveryPrime p) : VanishingOnLevelsAtEveryPrime p := by
  intro B c T hSt l hl n b hP V hV k f hf z hz
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hM := (GeneratorDifferences.functionNormBound_allJets_holds_atEveryPrime p B c T hSt V hV).1 k
  have tl := hT B c T hSt _ hM
  obtain ⟨y, -, hy⟩ := hP _ hM
  obtain ⟨S, -, hSS⟩ := tl.sub n b
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p c.ρ (st_M p V k) (TotalAndWeightOneDegreeBelow n b) := fun g => by rw [← hSS]; rfl
  have hs := (mem f).2 (mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV hf)
  have h1 : ∀ i : ℕ, ∀ z ∈ AbelianisationKernel p V, PP (T - DifferenceContractionEnd l) i f z = PP (SemisimplePart T) i f z := fun i => by
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih =>
      intro z hz
      have hg := fallingFactorial_correctedDerivative_mem_level_atEveryPrime hC hV hM tl.toTlA (hl _ hM).1 i hf
      have hg' := pp_mem_of_invariant (SemisimplePart T) S (fun g hg => (mem _).2 (tl.semisimplePartMem n b g ((mem g).1 hg))) i f hs
      have e1 := hy _ (mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV hg) z (abelianisationKernel_mem_level hz)
      have e2 : RightDefectOperator y (PP (T - DifferenceContractionEnd l) i f) z = 0 := by
        show y _ = 0
        rw [show (fun w : c.F => PP (T - DifferenceContractionEnd l) i f (z * w) - PP (T - DifferenceContractionEnd l) i f z - PP (T - DifferenceContractionEnd l) i f w) = 0 from
          funext fun w => by rw [level_mul_of_mem_abelianisationKernel hg hz]; simp, map_zero]
      have e3 := (tl.locs n _ (sk_DG_subset_sk_DJ p n b ((mem _).1 (S.sub_mem ((mem _).2 (mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime hC hV hg)) hg'))) V hV.2.1 hV.2.2).2
        (fun z hz => sub_eq_zero.2 (ih z hz)) z hz
      rw [SenOperatorOnFunctions.Top.fallingFactorial_succ, SenOperatorOnFunctions.Top.fallingFactorial_succ]
      simp only [CorrectedNilpotentPart, e2, map_sub, LinearMap.sub_apply, Pi.sub_apply, Pi.smul_apply, ih z hz] at e1 e3 ⊢
      linear_combination e1 + e3
  rw [h1 _ z hz]
  have h2 : f ∈ LinearMap.ker (PP (SemisimplePart T) (b + 1)) := Submodule.span_le.2 (by
    rintro e ⟨-, i, hi, -, he⟩
    show PP (SemisimplePart T) (b + 1) e = 0
    rw [SenOperatorOnFunctions.Top.fallingFactorial_apply_eigenvector _ _ _ e (hS _ _ T i e he),
      Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) (sub_self _), zero_smul])
    (tl.memSpanWeights n b f ((mem f).1 hs))
  exact congrFun h2 z

end

end AbsoluteGrothendieck.DepthThreeToAllJets.LevelVanishing

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.KernelSemisimplicity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem squarefreeAnnihilatorOnKernel_of_senOperatorWeightFacts_atEveryPrime (hS : SemisimplePartExists) (hT : SenOperatorWeightFactsAtEveryPrime p) : SquarefreeAnnihilatorOnKernelAtEveryPrime p := by
  intro B c T hSt l hl V hV j b n hZ f hf
  have tl := hT B c T hSt V hV
  obtain ⟨S, -, hSS⟩ := tl.sub j b
  have mem : ∀ g, g ∈ S ↔ g ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b) := fun g => by rw [← hSS]; rfl
  have key : ∀ e ∈ Submodule.span ℂ_[p] {e : c.F → ℂ_[p] | e ∈ QuotientBidegreeFunctionals p c.ρ V (TotalAndWeightOneDegreeBelow j b) ∧
      ∃ k : ℕ, k ≤ b ∧ k ≤ j ∧ e ∈ T.maxGenEigenspace (k : ℂ_[p])}, CorrectedNilpotentPart T l e ∈ functionsVanishingOn₂ p (AbelianisationKernel p V) := by
    intro e he
    refine Submodule.span_le (p := (functionsVanishingOn₂ p (AbelianisationKernel p V)).comap (CorrectedNilpotentPart T l)) |>.2 ?_ he
    rintro e ⟨he, k, -, -, hk⟩
    have := (sub_smul_mem_of_fallingFactorial_mem_of_nilpotent (T - DifferenceContractionEnd l) k (S ⊓ T.maxGenEigenspace (k : ℂ_[p])) (functionsVanishingOn₂ p (AbelianisationKernel p V))
      (fun g hg => ⟨(mem _).2 (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) j b k ((mem g).1 hg.1) hg.2).1.1,
        (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) j b k ((mem g).1 hg.1) hg.2).1.2⟩)
      (fun g hg => (sub_lf_mem_SK_maxGenEigenspace_nilpotent p tl.toTlA (hl V hV) j b k ((mem g).1 hg.1) hg.2).2)
      (fun g hg hz => (derivative_mem_functionsVanishingOn_abelianisationKernel p tl.toTlA hV (hl V hV).1 j b ((mem g).1 hg.1) hz).2) n).1 e ⟨(mem e).2 he, hk⟩ (hZ e he)
    show CorrectedNilpotentPart T l e ∈ functionsVanishingOn₂ p (AbelianisationKernel p V)
    convert this using 1
    simp only [CorrectedNilpotentPart, LinearMap.sub_apply, hS _ _ T k e hk]
    abel
  exact key f (tl.memSpanWeights j b f hf)

end AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity

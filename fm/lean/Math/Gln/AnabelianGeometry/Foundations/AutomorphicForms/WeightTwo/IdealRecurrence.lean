import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.TraceSeries

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def RecurrenceAtIdealsPrimeToLevel : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 → 4 ∣ N →
  ∀ (𝔞 : Ideal (𝓞 (Fx W))) (x : Ideal (𝓞 (Fx W)) → Qb) (a : 𝓞 (Fx W) → ℤ),
    IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W))}) → IsMultiplicativeSystem W N x → (∀ 𝔫, ∃ z : ℤ, x 𝔫 = z) →
    (fun ν => ((a ν : ℤ) : ℂ)) = sr W x 0 𝔞 N → HilbertQuasimodularForms.HasHeckeRecurrence N a

def IdealRecurrenceTwoAdicProperty : Prop := ∀ (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (S : Set (ValuationSubring ℚ))
  (r : W' →* GL (Fin 2) ℤ_[2]) (St : Finset (Ideal (𝓞 (Fx W')))) (Ω : Subfield ℂ)
  (abv : AbsoluteValue Ω ℝ) (hΩ : ∀ (τ : HilbertQuasimodularForms.T (Fx W')) (x : Fx W'), ((τ x : ℝ) : ℂ) ∈ Ω),
  HilbertQuasimodularForms.Dat (Fx W') Ω abv → NP W' S r → AreOddMaximalIdeals W' St → Even (Module.finrank ℚ (Fx W')) → Even #St →
  Lc W' (RingHom.id ℤ_[2]) St r →
  (∃ (a y ν : ℕ) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ)
      (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → Φ)
      (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → MarkedProTwoPresentation.Z2)
      (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → MarkedProTwoPresentation.Z2)
      (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W')))) (π : Φ →* W' ⧸ UnramifiedOffSetKernel W' St)
      (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St → W'), LocalDataAtPlaces W' St ν x e q r I π g) →
  ∃ (N : ℕ) (x : Ideal (𝓞 (Fx W')) → Qb), 4 ∣ N ∧ N ≠ 0 ∧ IsMultiplicativeSystem W' N x ∧ IsRationalFrobeniusTrace W' W' r N x ∧
    ∀ 𝔞 : Ideal (𝓞 (Fx W')), IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W'))}) →
      ∃ (N₁ : ℕ) (a : 𝓞 (Fx W') → ℤ), N₁ ≠ 0 ∧ HilbertQuasimodularForms.HasHeckeRecurrence N a ∧ HilbertQuasimodularForms.HasAdicSeriesApproximation Ω abv N₁ a ∧
        (fun ν => ((a ν : ℤ) : ℂ)) = sr W' x 0 𝔞 N

def IdealRecurrenceImplication₂ : Prop :=
  N1 → UnramifiedTowerFamily.Q1 → MarkedProTwoPresentation.MarkingAndUniversalMatrices → MarkedProTwoPresentation.PointConditionStatement → MarkedProTwoPresentation.C1 → TwoAdicEmbeddingLevelStatement → WittVectorBaseProperties → Mx → ComplexSubfieldLevelStatement → CharactersTrivialModMaximal → ResiduallyTrivialRepIsPoint → IntegralModelOfRepresentations → WittFractionCoeffsToIntegers → RecurrenceAtIdealsPrimeToLevel → IdealRecurrenceTwoAdicProperty
def IdealRecurrenceImplication : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → N2d → N2e → S0 → LA → IdealRecurrenceTwoAdicProperty → HilbertQuasimodularForms.ModularFunctionMainTheorem → TwoAdicTraceWeights.FixedFieldTwoAdicHypothesis

end RealQuadraticModularity
end G
end PadicSections

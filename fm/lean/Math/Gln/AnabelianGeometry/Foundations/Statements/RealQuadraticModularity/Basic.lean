import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HilbertModularity.PeriodicTwist

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def X4 (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → Ideal.absNorm 𝔭 % 4 = 1 → x 𝔭 ≠ 0

def FiniteIndexToCongruenceModularity : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → Qb)
  (𝒜 : Finset (Ideal (𝓞 (Fx W)))), TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → N ≠ 0 → 4 ∣ N →
  IsMultiplicativeSystem W N x → X4 W N x → IsNarrowClassRepresentatives W 𝒜 →
  (∀ 𝔱 ∈ 𝒜, ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (Fx W)), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧
    HilbertQuasimodularForms.IsHilbertModular Δ (fun _ => 2) (HilbertQuasimodularForms.ev (sr W x 0 𝔱 1))) →
  ∀ 𝔱 : Ideal (𝓞 (Fx W)), 𝔱 ≠ ⊥ → ∃ M : ℕ, M ≠ 0 ∧
    HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) M) (fun _ => 2) (HilbertQuasimodularForms.ev (sr W x 0 𝔱 1))

def FrobeniusTraceSystemCondition : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (S : Set (ValuationSubring ℚ))
  (r : W →* GL (Fin 2) ℤ_[2]) (N : ℕ) (x : Ideal (𝓞 (Fx W)) → Qb),
  NP W S r → 4 ∣ N → IsRationalFrobeniusTrace W W r N x → X4 W N x

def LevelOneSeriesFromCoprimeSeries : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → Qb),
  TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → N ≠ 0 → 4 ∣ N → IsMultiplicativeSystem W N x →
  (∀ 𝔞 : Ideal (𝓞 (Fx W)), IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W))}) → 𝔞 ≠ ⊥ →
    ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (Fx W)), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧
      HilbertQuasimodularForms.IsHilbertModular Δ (fun _ => 2) (HilbertQuasimodularForms.ev (sr W x 0 𝔞 N))) →
  ∀ 𝔱 : Ideal (𝓞 (Fx W)), 𝔱 ≠ ⊥ → IsCoprime 𝔱 (Ideal.span {(N : 𝓞 (Fx W))}) →
    ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (Fx W)), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧
      HilbertQuasimodularForms.IsHilbertModular Δ (fun _ => 2) (HilbertQuasimodularForms.ev (sr W x 0 𝔱 1))

def ShiftWithPrimeNormsOneModFour : Prop := ∀ (F : Type) [Field F] [NumberField F] (c d : 𝓞 F), c ≠ 0 → IsCoprime c d →
  (8 : 𝓞 F) ∣ c → (8 : 𝓞 F) ∣ d - 1 → ∃ y : 𝓞 F, ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → d + c * y ∈ 𝔭 →
    Ideal.absNorm 𝔭 % 4 = 1

def TotallyPositiveScalingModularity : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (μ : F) (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (V : HilbertQuasimodularForms.T F → ℤ) (h : (HilbertQuasimodularForms.T F → ℂ) → ℂ),
    HilbertQuasimodularForms.IsTotallyPositiveElement μ → HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ → HilbertQuasimodularForms.IsHilbertModular Δ V h →
    ∃ Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ' ∧
      HilbertQuasimodularForms.IsHilbertModular Δ' V (fun z => h (fun τ => ((τ μ : ℝ) : ℂ) * z τ))

def FdOf : Prop := HilbertQuasimodularForms.F0 → TotallyPositiveScalingModularity
def XnOf : Prop := CharactersAndValuations.FixedFieldPrimesAndOrbits → FrobeniusTraceSystemCondition
def LevelOneSeriesReduction : Prop := TotallyPositiveScalingModularity → Mx → LevelOneSeriesFromCoprimeSeries
def RealQuadraticModularityReduction : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → Mx → Ce → ModularityOfModularSeries → FrobeniusTraceSystemCondition → LevelOneSeriesFromCoprimeSeries → FiniteIndexToCongruenceModularity → S0 → LA → IdealRecurrenceTwoAdicProperty → HilbertQuasimodularForms.FiniteIndexModularityCriterion →
  (N2 → TwoAdicTraceWeights.FixedFieldTwoAdicHypothesis) ∧ (N2d → N2e → TwoAdicTraceWeights.FixedFieldTwoAdicHypothesis)

end RealQuadraticModularity
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LevelGamma1

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def TotallyRealModularFormProperty : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (A : 𝓞 F → ℂ) (C : ℝ), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ → HilbertQuasimodularForms.HasPolynomialTraceGrowth A →
    (∀ ν, ‖A ν‖ ≤ C * |(HilbertQuasimodularForms.IntegerNormOfAlgebraicInteger ν : ℝ)| ^ (3 / 4 : ℝ)) → HilbertQuasimodularForms.IsHilbertModular Δ (fun _ => 2) (HilbertQuasimodularForms.ev A) →
    ∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, HilbertQuasimodularForms.ph (fun _ => 2) (HilbertQuasimodularForms.ev A) z ≤ B

def MultiplicativeCoefficientBound : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), 4 ∣ N → ∃ C : ℝ,
  ∀ x : Ideal (𝓞 (Fx W)) → Qb, IsMultiplicativeSystem W N x →
    (∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ∃ a : ℤ, x 𝔭 = (a : Qb) ∧ a ^ 2 ≤ 4 * (Ideal.absNorm 𝔭 : ℤ)) →
    ∀ 𝔫 : Ideal (𝓞 (Fx W)), ‖((x 𝔫 : Qb) : ℂ)‖ ≤ C * (Ideal.absNorm 𝔫 : ℝ) ^ (3 / 4 : ℝ)

def FixedFieldLevelProposition : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (𝔱 : Ideal (𝓞 (Fx W))) (M₀ : ℕ),
  TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → 𝔱 ≠ ⊥ → M₀ ≠ 0 → ∃ M : ℕ, M ≠ 0 ∧
    (∀ γ ∈ HilbertQuasimodularForms.Γ (Fx W) M, G1 W 𝔱 M₀ γ.1) ∧
    ∀ x : Ideal (𝓞 (Fx W)) → Qb, HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) M₀) (fun _ => 2) (HilbertQuasimodularForms.ev (sr W x 0 𝔱 1)) →
      ∀ γ, G1 W 𝔱 M γ → ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W),
        HilbertQuasimodularForms.ev (sr W x 0 𝔱 1) (HilbertQuasimodularForms.mobiusMatrixAction γ z) =
          (∏ τ : HilbertQuasimodularForms.T (Fx W), HilbertQuasimodularForms.jM γ z τ ^ 2 / ((τ γ.det : ℝ) : ℂ)) * HilbertQuasimodularForms.ev (sr W x 0 𝔱 1) z

def TwoAdicRepRestrictionProposition : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2])
  (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')], NP W S r → RealQuadraticChain W W' → 2 ≤ Module.finrank ℚ (Fx W') →
    HasHolomorphicTraceSeries W W' r → HasGamma1CuspidalTraces W W' r

def RealQuadraticFirstImplication : Prop := HilbertQuasimodularForms.F0 → HilbertQuasimodularForms.ReductionTheoryTotallyReal → HilbertQuasimodularForms.FourierExpansionCauchyBound → HilbertQuasimodularForms.DmL → HilbertQuasimodularForms.FourierExpansionAuxiliaryProperty → HilbertQuasimodularForms.DmB → TotallyRealModularFormProperty

def RealQuadraticSecondImplication : Prop := HilbertQuasimodularForms.F0 → Mx → CharactersAndValuations.FixedFieldPrimesAndOrbits → Ce → ModularityOfModularSeries → FrobeniusTraceSystemCondition → LevelOneSeriesFromCoprimeSeries → FiniteIndexToCongruenceModularity → FixedFieldLevelProposition → TotallyRealModularFormProperty → MultiplicativeCoefficientBound → TwoAdicRepRestrictionProposition

def RealQuadraticTraceImplication : Prop := Mx → ModularityOfModularSeries → FixedFieldLevelProposition → N2a → N2c

end RealQuadraticModularity
end G
end PadicSections

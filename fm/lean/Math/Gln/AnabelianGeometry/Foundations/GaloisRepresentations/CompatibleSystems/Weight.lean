import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.TraceIntegrality
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset
open RealQuadraticModularity (Fx Qb sr)

section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def th (s : F) (φ P : IntegralParamQuaternionAlgebra a b → ℂ) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ := ∑' γ : IntegralParamQuaternionAlgebra a b, φ γ * P γ * HilbertQuasimodularForms.eF (s * nr γ) z
def ea (x : F) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ))
def pr (s : F) (γ η : IntegralParamQuaternionAlgebra a b) : F := 2 * s * (γ * star η).re
end
def ForAllThetaData (X : ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), F → (IntegralParamQuaternionAlgebra a b → ℂ) → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (s : F) (φ : IntegralParamQuaternionAlgebra a b → ℂ), IsTotallyDefinite a b →
  2 ≤ Module.finrank ℚ F → HilbertQuasimodularForms.IsTotallyPositiveElement s → IsFiniteSchwartzFunction φ → X F a b s φ
def T0 : Prop := ForAllThetaData fun F _ _ a b s φ => (∀ ν : F, {γ | φ γ ≠ 0 ∧ s * nr γ = ν}.Finite) ∧ ∀ k, ∀ P ∈ HarmonicPolynomials a b k,
  DifferentiableOn ℂ (th s φ P) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, Summable fun γ => φ γ * P γ * HilbertQuasimodularForms.eF (s * nr γ) z
def P4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (s : F), IsTotallyDefinite a b → HilbertQuasimodularForms.IsTotallyPositiveElement s → ∃ c : ℂ, c ≠ 0 ∧ ∀ (μ : F) (γ₀ : IntegralParamQuaternionAlgebra a b) (k : HilbertQuasimodularForms.T F → ℕ), μ ≠ 0 → ∀ P ∈ HarmonicPolynomials a b k, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F,
  ((Algebra.norm ℚ μ : ℚ) : ℂ) ^ 4 * (∏ τ : HilbertQuasimodularForms.T F, z τ ^ (2 + 2 * k τ)) * th s (fun γ => if HasIntegralCoordinates₂ (μ⁻¹ • (γ - γ₀)) then 1 else 0) P z =
    c * th s (fun η => if ∀ δ, HasIntegralCoordinates₂ δ → ea (pr s (μ • δ) η) = 1 then ea (pr s γ₀ η) else 0) P fun τ => -(z τ)⁻¹
def QuaternionGaussSumStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (d t : 𝓞 F) (R : Finset (IntegralParamQuaternionAlgebra a b)), d ≠ 0 → IsCoprime d (2 * a * b * t * ((discr F : ℤ) : 𝓞 F)) →
  (∀ γ ∈ R, HasIntegralCoordinates₂ γ) → (∀ δ, HasIntegralCoordinates₂ δ → ∃! γ, γ ∈ R ∧ HasIntegralCoordinates₂ ((d : F)⁻¹ • (δ - γ))) →
  ∑ γ ∈ R, ea ((t : F) * nr γ / d) = ((Algebra.norm ℚ (d : F) : ℚ) : ℂ) ^ 2
def ThetaTransformationLaw₂ : Prop := ForAllThetaData fun F _ _ a b s φ => ∀ σ : Matrix.SpecialLinearGroup (Fin 2) F, ∃ φ' : IntegralParamQuaternionAlgebra a b → ℂ, IsFiniteSchwartzFunction φ' ∧ ∀ k, ∀ P ∈ HarmonicPolynomials a b k,
  (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl σ (wt k) (th s φ P)) (th s φ' P)
def ThetaSeriesModular : Prop := ForAllThetaData fun F _ _ a b s φ => ∃ M : ℕ, M ≠ 0 ∧ ∀ k, ∀ P ∈ HarmonicPolynomials a b k, HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) (wt k) (th s φ P)
def ThetaSeriesBounded : Prop := ForAllThetaData fun F _ _ a b s φ => ∀ k, k ≠ 0 → ∀ P ∈ HarmonicPolynomials a b k, ∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, HilbertQuasimodularForms.ph (wt k) (th s φ P) z ≤ B
def EntriesAreThetaSums : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (h : ℕ) (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (𝔱 : Ideal (𝓞 F)) (i j : Fin h), IsTotallyDefinite a b → 2 ≤ Module.finrank ℚ F → B3 B → 𝔱 ≠ ⊥ →
  ∃ (n : ℕ) (s : Fin n → F) (φ : Fin n → IntegralParamQuaternionAlgebra a b → ℂ), (∀ e, HilbertQuasimodularForms.IsTotallyPositiveElement (s e) ∧ IsFiniteSchwartzFunction (φ e)) ∧ ∀ k, k ≠ 0 → ∀ P ∈ HarmonicPolynomials a b k, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F,
    HasSum (fun ν : 𝓞 F => (if HilbertQuasimodularForms.Pos ν ∧ ν ∈ 𝔱 then (∑ γ ∈ B (Ideal.span {ν} / 𝔱) i j, P γ.1 / pk k (nr γ.1)) * pk k (ν : F) else 0) *
      HilbertQuasimodularForms.eF (ν : F) z) (∑ e, pk k (s e) * th (s e) (φ e) P z)
def SystemDeterminesWeight : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (l M : ℕ) (St 𝒜 : Finset (Ideal (𝓞 (Fx W)))) (k k' : HilbertQuasimodularForms.T (Fx W) → ℕ) (y : Ideal (𝓞 (Fx W)) → Qb), l.Prime → TwoAdicTraceWeights.IsOpenContainingConjugations W →
  2 ≤ Module.finrank ℚ (Fx W) → M ≠ 0 → RealQuadraticModularity.IsNarrowClassRepresentatives W 𝒜 → SatisfiesHeckeRecursion l St y → HasBoundedForms W M 𝒜 k y → HasBoundedForms W M 𝒜 k' y → k' = k

def SystemWeightBaseImplication : Prop := SplitCompletionSolution → QuaternionGaussSumStatement
def SystemWeightFirstImplication : Prop := T0 → P4 → ThetaTransformationLaw₂
def SystemWeightSecondImplication : Prop := T0 → P4 → QuaternionGaussSumStatement → ThetaSeriesModular
def SystemWeightThirdImplication : Prop := HilbertQuasimodularForms.F0 → HilbertQuasimodularForms.ReductionTheoryTotallyReal → T0 → ThetaTransformationLaw₂ → ThetaSeriesModular → ThetaSeriesBounded
def SystemWeightFourthImplication : Prop := T0 → EntriesAreThetaSums

end CompatibleSystemConstruction
end G
end PadicSections

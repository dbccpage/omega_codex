import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.CayleyRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators

def St_tDe : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (b : (Fin (n * n) → EE k) → ℂ), ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → ContDiff ℝ (⊤ : ℕ∞) (ProductSquaredCayleyOperator b) ∧ HasCompactSupport (ProductSquaredCayleyOperator b) ∧ (IsArchimedeanTestFunction₂ b → IsArchimedeanTestFunction₂ (ProductSquaredCayleyOperator b)) ∧
  ∀ u, tE (ProductSquaredCayleyOperator b) u = ((2 * Real.pi * I) ^ n) ^ (2 * Fintype.card (k →+* ℂ)) * sP (fun _ => 2) (coordinateDet u) * tE b u
def FourierCayleyDualSide : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), ∃ c : ℂ, c ≠ 0 ∧ ∀ (M : (Ad k)ˣ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (φ : G k n → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (w : ℂ),
  ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → LocalZetaFunction.B0 ∅ M μ (tE (ProductSquaredCayleyOperator b)) φ w = c * LocalZetaFunction.B0 ∅ M μ (tE b) φ (w + 2)
def ExistsTestFunctionZetaNonzero : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M (g : Sys k) (φ : G k n → ℂ) (σ₁ : ℝ), 0 < n → MatrixZetaIntegrals.Vec S M g φ → ∃ b : (Fin (n * n) → EE k) → ℂ, IsArchimedeanTestFunction₂ b ∧ ∃ w : ℂ, σ₁ < w.re ∧ LocalZetaFunction.A0 M b φ w ≠ 0
def GodementJacquetTestFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n M₀ : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k) (φ : G k n → ℂ), 0 < n → DeepCharacters.IsPlacesOverModulus M₀ T → MatrixZetaIntegrals.Vec T M a φ →
  ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M₀ ^ (2 * j)), DeepCharacters.Dch M₀ j χ → (∀ u ∉ T, ‖(DeepCharacters.dc χ u : ℂ)‖ = 1) ∧ ∃ (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (κ b₁ : ℝ) (c : ℂ), 0 < κ ∧
    ∀ b : (Fin (n * n) → EE k) → ℂ, ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → ∃ Z : ℂ → ℂ, ArchimedeanWhittaker.IsEntireBoundedInStrips Z ∧ ∀ s : ℂ, (n : ℝ) * n + 2 < s.re →
      (∀ L : ℂ, GammaMultiplicativity.LR T a (DeepCharacters.dc χ) s L → Z (s + ((n : ℂ) - 1) / 2) = κ * L * LocalZetaFunction.A0 M b φ (s + ((n : ℂ) - 1) / 2)) ∧
      ∀ L' : ℂ, GammaMultiplicativity.LR T (GammaMultiplicativity.iv a) (fun u => (DeepCharacters.dc χ u : ℂ)⁻¹) s L' → Z (1 - s + ((n : ℂ) - 1) / 2) = c * exp (b₁ * s) * LocalZetaFunction.B0 ∅ M μ (tE b) φ (s + ((n : ℂ) - 1) / 2) * L'
def St_rel : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (M₀ : ℕ) (T : Finset (Pl k)) (a : Sys k) (l : (k →+* ℂ) → Multiset ℂ), DeepCharacters.IsPlacesOverModulus M₀ T → HasVectorWithParameters T a l →
  ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ χ : DirichletCharacter ℂ (M₀ ^ (2 * j)), DeepCharacters.Dch M₀ j χ → EulerProductCayleyRelation T a (DeepCharacters.dc χ) (∑ σ, l σ)

end GeneralLinearForms.CayleyRelation

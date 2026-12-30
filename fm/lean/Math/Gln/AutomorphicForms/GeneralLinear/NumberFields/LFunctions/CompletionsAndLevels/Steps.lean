import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers

open NumberField Filter RamanujanSelberg Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalMaassForms

def St_sa : Prop := ∀ (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (D : G ℚ 2 → ℂ), Continuous D → (∀ γ g, D (rat γ * g) = D g) → (∀ x : GL (Fin 2) ℝ, 0 < x.val.det → D (infinitePlaceEmbedding _ e x) = 0) →
  (∀ u : (Ad ℚ)ˣ, pinf u.val = 1 → (∀ v, ‖pv v u.val‖ = 1) → ∀ g, D (g * blockScalarDiagonal 1 u) = D g) → D = 0
def AdelicEigenformExists : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) l φ, IsMaassCuspFormGammaZero (n := 1) χ l φ → ∃ (ψ : G ℚ 2 → ℂ) (β : Sys ℚ), IsCuspForm ψ ∧ (∀ τ, HasInfinitesimalCharacter τ ψ l) ∧
  (∀ (p : ℕ) v, q v = p → ¬ p ∣ N → (Sat v ψ (β v) ∧ (β v).prod = χ p) ∧ ∃ c, IsInverseEulerSeries c (β v) ∧ ∀ j x, HeckeEigen χ (p ^ j) φ x → x = c j) ∧
  (∀ v, LocalLevelBound.IsFixedByLastRowCongruence (m := 1) v (N : v.adicCompletion ℚ) (finitePlaceEmbedding v) ψ) ∧ ∀ (p : ℕ) v c, q v = p → p ∣ N → (∀ g, Tm χ p φ g = c * φ g) → IsUOperatorEigenfunction v 1 ψ (√(q v) * c)
def AdelisationOfMaassForms : Prop := St_sa → AdelicEigenformExists
def St_det : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (r : GaloisGroup ℚ →ₜ* GL (Fin 2) ℂ) (β : Sys ℚ), N ≠ 0 → (Set.range r).Finite →
  (∀ᶠ v in cofinite, HasPolynomial r v (pol (β v)) ∧ (β v).prod = χ (Ideal.absNorm v.asIdeal)) → (∀ σ ζ (c : ℕ), IsPrimitiveRoot ζ N → σ ζ = ζ ^ c → (r σ).val.det = χ c) ∧
    (χ (-1) = 1 → ∀ σ (ι : AlgebraicClosure ℚ →+* ℂ), (∀ z, ι (σ z) = conj (ι z)) → r σ = 1 ∨ r σ = -1)
def St_even : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) l φ, IsMaassCuspFormGammaZero (n := 1) χ l φ → χ (-1) = 1

end GeneralLinearForms.MainTheorems₃.MaassForms₂

import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement

open NumberField Polynomial

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.ClassicalForms

def Attained : Prop := ∀ m : ℕ, 0 < m → ∃ (N : ℕ) (χ : DirichletCharacter ℂ N) (φ : GL (Fin (m + 1)) ℝ → ℂ), IsMaassCuspFormGammaZero χ (Multiset.replicate (m + 1) 0) φ ∧
  LapFn N ((((m : ℂ) + 1) ^ 3 - (m + 1)) / 24) φ ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ c : ℕ → ℂ, ∀ j, HeckeEigen χ (p ^ j) φ (c j)

def poly (R : Type) [CommRing R] (n : ℕ) : R[X] := (X + 2) * ∏ i ∈ Finset.range n, (X - C (18 * ((i : R) + 1))) + 6
def St_poly : Prop := ∀ n ≥ 1, (poly ℚ n).Monic ∧ (poly ℚ n).natDegree = n + 1 ∧ Irreducible (poly ℚ n) ∧ (poly ℝ n).Splits ∧
  ∃ (u : ℚ_[3]) (Q : ℚ_[3][X]), poly ℚ_[3] n = (X - C u) * Q ∧ Irreducible Q
def St_standard : Prop := ∀ (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ) (π : Γ →* Equiv.Perm (Fin (n + 1))), (∀ a b, ∃ g, π g a = b) →
  (∀ a b c, b ≠ a → c ≠ a → ∃ g, π g a = a ∧ π g b = c) → ∃ r : Γ →* GL (Fin n) ℂ, LanglandsGroupStatements.IsIrreducible r
def St_field : Prop := ∀ n ≥ 1, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin n) ℂ), LanglandsGroupStatements.IsIrreducible r ∧ IsTotallyReal E
def St_attained : Prop := AdelicTransferComparison.Transfers → Attained

end GeneralLinearForms.Examples₂

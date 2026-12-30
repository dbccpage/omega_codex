import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps

open Matrix MeasureTheory
open ModelCorollaries.Statement (Rep)
open Subgroup (connectedComponentOfOne)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
open GeneralLinearForms.Link.SatoTateComponents (LieIrr)

abbrev ComplexSquareMatrix₆ (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
section
variable {d : ℕ} (W : Submodule ℂ (ComplexSquareMatrix₆ d))
def StarLie : Prop := 1 ∈ W ∧ ∀ X ∈ W, Xᴴ ∈ W ∧ ∀ Y ∈ W, X * Y - Y * X ∈ W
def Prim : Prop := StarLie W ∧ ModelCorollaries.Statement.IsIrreducible fun X : W => X.1
def Keeps (s : UnitaryMatrixGroup₂ d) : Prop := ∀ X ∈ W, s.1 * X * star s.1 ∈ W
def Exps (P : Subgroup (UnitaryMatrixGroup₂ d)) : Prop := ∀ X ∈ W, Xᴴ = -X → X.trace = 0 → ∃ s ∈ P, s.1 = NormedSpace.exp X
def Over (B : UnitaryMatrixGroup₂ d) : Prop := ∀ X : ComplexSquareMatrix₆ d, Xᵀ * B.1 + B.1 * X = 0 → X ∈ W
end

def St_gen : Prop := ∀ d (W : Submodule ℂ (ComplexSquareMatrix₆ d)) P, Exps W P → (W = ⊤ → Full P) ∧ ∀ (B : UnitaryMatrixGroup₂ d) (ε : ℂ), ε = 1 ∨ ε = -1 → B.1ᵀ = ε • B.1 → Over W B → Holds P B ε
def St_ratio : Prop := ∀ d (W : Submodule ℂ (ComplexSquareMatrix₆ d)), Prim W →
  ((∃ s : UnitaryMatrixGroup₂ d, Keeps W s ∧ Ratios s.1.charpoly.roots) ∨ (∃ H ∈ W, H.IsHermitian ∧ HasDistinctDifferences₂ H.charpoly.roots) ∨ d = 2) → W = ⊤
def St_three : Prop := ∀ W : Submodule ℂ (ComplexSquareMatrix₆ 3), Prim W → W = ⊤ ∨ ∃ B : UnitaryMatrixGroup₂ 3, B.1ᵀ = B.1 ∧ Over W B ∧ ∀ s, Keeps W s → ∃ c : ℂ, s.1ᵀ * B.1 * s.1 = c • B.1

structure Poles (Q X : Type) [Group Q] [MulAction Q X] (p q : ℕ) : Prop where
  fin : Finite Q
  two : ∀ s : Q, s ≠ 1 → Nat.card (MulAction.fixedBy X s) = 2
  orbits : ∃ x : Fin 3 → X, (∀ y, ∃! i, y ∈ MulAction.orbit Q (x i)) ∧ ∀ i, IsCyclic (MulAction.stabilizer Q (x i)) ∧ Nat.card (MulAction.stabilizer Q (x i)) = ![2, p, q] i
  list : (p = 2 ∧ 2 ≤ q ∧ Nat.card Q = 2 * q) ∨ p = 3 ∧ (q, Nat.card Q) ∈ [(3, 12), (4, 24), (5, 60)]
def St_klein : Prop := ∀ (Q X : Type) [Group Q] [MulAction Q X] p q, Poles Q X p q → Klein Q p q

variable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable {Γ} in
def Flat {d : ℕ} (ρ : Rep Γ d) : Prop := ∀ y ∈ connectedComponentOfOne Γ, Scalar (ρ y).1
def St_lie : Prop := ∀ d (ρ : Rep Γ d), Irr ρ → ∃ W, StarLie W ∧ (∀ x, Keeps W (ρ x)) ∧ Exps W ρ.1.range ∧ (LieIrr ρ → Prim W) ∧ ((∀ X ∈ W, Scalar X) → Flat ρ) ∧
  ∀ B : ComplexSquareMatrix₆ d, (∀ x, (ρ x).1ᵀ * B * (ρ x).1 ∈ ℂ ∙ B) → ∀ X ∈ W, Xᵀ * B + B * X ∈ ℂ ∙ B
def St_prime : Prop := ∀ d (ρ : Rep Γ d), d.Prime → Irr ρ → ¬LieIrr ρ → ¬Flat ρ → Monomial ρ.1.range
variable [MeasurableSpace Γ] (μ : Measure Γ)
def St_form : Prop := ∀ d (ρ : Rep Γ d) (η : Γ → ℂ), Irr ρ → Automorphic.IsChar 1 η → (∀ x, (ρ x).1.trace = conj (ρ x).1.trace * η x) →
  ∃ (B : UnitaryMatrixGroup₂ d) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ B.1ᵀ = ε • B.1 ∧ (∀ x, (ρ x).1ᵀ * B.1 * (ρ x).1 = η x • B.1) ∧ ∫ x, (ρ (x ^ 2)).1.trace / η x ∂μ = ε ∧
    (3 ≤ d → ¬Flat ρ → ∫ x, traceNormSq (ρ x) ^ 2 ∂μ = 3 → Holds ρ.1.range B ε)
variable {Γ} in
def Tri (ρ : Rep Γ 2) (p q : ℕ) : Prop := ∀ h : ℝ → ℂ, Continuous h → ∫ x, h ‖(ρ x).1.trace‖ ∂μ = (avg 2 h + avg p h + avg q h - h 2) / 2
def St_tri : Prop := ∀ ρ : Rep Γ 2, Irr ρ → (Monomial ρ.1.range → Tri μ ρ 2 0) ∧
  (Flat ρ → ∃ (X : Type) (_ : MulAction (ρ.1.range ⧸ Subgroup.center ρ.1.range) X) (p q : ℕ), Poles (ρ.1.range ⧸ Subgroup.center ρ.1.range) X p q ∧ Tri μ ρ p q)

def Compact : Prop := SatoTateComponents.ForLie fun Γ _ _ _ => St_lie Γ ∧ St_prime Γ ∧
  ∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ], St_form Γ μ ∧ St_tri Γ μ

end GeneralLinearForms.Link.SatoTateGroupIdentification

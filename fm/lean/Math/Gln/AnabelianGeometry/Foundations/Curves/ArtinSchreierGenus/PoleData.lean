import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveTowers.HigherGenusLevel
noncomputable section
open Classical
namespace PadicSections.G.PoleData
open PadicSections.B PadicSections.G.Mv

def Pole (p : ℕ) {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F) (f : F) : Prop :=
  (∀ W : HPlace k F, W ≠ V → f ∈ W.1) ∧
    ∃ n : ℕ, 3 < n ∧ ¬ p ∣ n ∧ ∀ π : F, IsUnif V π → V.1.valuation (f * π ^ n) = 1

def Fn : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p],
  p.Prime → IsAlgClosed k → IsFunField k F → ∀ V : HPlace k F, ∃ f : F, Pole p V f

def Gen : Prop := ∀ (p : ℕ) (k F X : Type) [Field k] [Field F] [Field X] [Algebra k F] [Algebra F X]
    [Algebra k X] [IsScalarTower k F X] [CharP k p] (V : HPlace k F) (f : F) (c : k) (z₁ z₂ : X),
    p.Prime → IsAlgClosed k → IsFunField k F → Pole p V f → z₁ ^ p - z₁ = algebraMap F X f →
    z₂ ^ p - z₂ = algebraMap F X (algebraMap k F c * f) →
    FiniteDimensional F (IntermediateField.adjoin F ({z₁, z₂} : Set X)) ∧
      ∃ g : ℕ, IsGenus k (IntermediateField.adjoin F ({z₁, z₂} : Set X)) g ∧ 2 ≤ g

def Mov : Prop := ∀ (p : ℕ) (k F X : Type) [Field k] [Field F] [Field X] [Algebra k F] [Algebra F X]
    [Algebra k X] [IsScalarTower k F X] [CharP k p] (V : HPlace k F) (f : F) (c : k) (z₁ z₂ : X),
    p.Prime → IsAlgClosed k → IsFunField k F → Pole p V f → z₁ ^ p - z₁ = algebraMap F X f →
    z₂ ^ p - z₂ = algebraMap F X (algebraMap k F c * f) → (∀ N : ℕ, 1 ≤ N → c ^ p ^ N ≠ c) →
    IsNonIsotrivial k (IntermediateField.adjoin F ({z₁, z₂} : Set X))

end PadicSections.G.PoleData

import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def DegreeTwoFunctionOfPencil : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g →
    ∀ D : HDiv k F, (∀ V, 0 ≤ D V) → D.deg ≤ 2 → 2 ≤ Module.finrank k (LSp D) →
      ∃ x : F, Module.finrank (IntermediateField.adjoin k {x}) F = 2

def HyperellipticSubfieldStable : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g →
    ∀ x : F, Module.finrank (IntermediateField.adjoin k {x}) F = 2 →
    ∀ τ : ConstantPreservingAut₃ k F, (∀ c : k, τ.σ (algebraMap k F c) = algebraMap k F c) →
      ∀ y ∈ IntermediateField.adjoin k {x}, τ.σ y ∈ IntermediateField.adjoin k {x}

def HyperellipticOddPrimeAutFixesPlace : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → q ≠ 2 → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ x : F, Module.finrank (IntermediateField.adjoin k {x}) F = 2 →
    ∀ (τ : ConstantPreservingAut₃ k F) (p : ℕ), p.Prime → Odd p →
      (∀ c : k, τ.σ (algebraMap k F c) = algebraMap k F c) → (∀ y : F, (τ.σ : F → F)^[p] y = y) →
      (∀ y ∈ IntermediateField.adjoin k {x}, τ.σ y ∈ IntermediateField.adjoin k {x}) →
      ∃ V : HPlace k F, HPlace.push τ V = V

theorem not_hyperelliptic_of_stable_of_fixesPlace (hD : DegreeTwoFunctionOfPencil.{u} q) (hS : HyperellipticSubfieldStable.{u} q) (hX : HyperellipticOddPrimeAutFixesPlace.{u} q) :
    NonhyperellipticOfFreeAut.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq τ p hp hpo hτk hτp _ hτfree D hD0 hDd
  by_contra hc
  obtain ⟨x, hx⟩ := hD k F hq hk hF g hg hg2 D hD0 hDd (by omega)
  have hq2 : q ≠ 2 := by rintro rfl; omega
  obtain ⟨V, hV⟩ := hX k F hq hq2 hk hF x hx τ p hp hpo hτk hτp (hS k F hq hk hF g hg hg2 x hx τ hτk)
  exact hτfree V hV

end O
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants

noncomputable section

open Classical

namespace PadicSections.G.ConstantFieldDescentStatement

open PadicSections.B PadicSections.G.ZarhinThetaJacobians

def fK {K k Fk : Type} [Field K] [Field k] [Algebra K k] [Field Fk] [Algebra k Fk]
    (L : IntermediateField K k) (F₀ : Subfield Fk) : Subfield Fk :=
  Subfield.closure (algebraMap k Fk '' (L : Set k) ∪ (F₀ : Set Fk))

def GxD : Prop :=
  ∀ (p : ℕ) (K k : Type) [Field K] [Field k] [Algebra K k], p.Prime → CharP K p →
    IsAlgClosure K k →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (F₀ : Subfield Fk) (g : ℕ), IsFunField k Fk →
    IsGenus k Fk (g : ℤ) → 1 ≤ g → Kf (k := k) K F₀ →
    ∃ K' : IntermediateField K k, FiniteDimensional K K' ∧
      ∀ K'' : IntermediateField K k, K' ≤ K'' → FiniteDimensional K K'' →
        (∀ (n : ℕ) (x : Fin n → Fk) (c : Fin n → k), (∀ i, x i ∈ fK K'' F₀) → c ≠ 0 →
            ∑ i, c i • x i = 0 →
          ∃ c' : Fin n → k, (∀ i, c' i ∈ K'') ∧ c' ≠ 0 ∧ ∑ i, c' i • x i = 0) ∧
        ∃ (v₀ : HPlace k Fk) (κ₀ : HDiv k Fk), κ₀.deg = (g : ℤ) - 1 ∧
          Module.finrank k (LSp (2 • κ₀)) = g ∧
          (∀ v : HPlace k Fk, (v = v₀ ∨ v ∈ κ₀.support) →
            (∃ t ∈ fK K'' F₀, IsUnif v t) ∧
              ∀ f ∈ fK K'' F₀, f ∈ v.1 → ∃ c ∈ K'', v.1.valuation (f - algebraMap k Fk c) < 1) ∧
          ∀ N : ℕ, LSp ((N : ℤ) • Finsupp.single v₀ 1) =
            Submodule.span k ((LSp ((N : ℤ) • Finsupp.single v₀ 1) : Set Fk) ∩ fK K'' F₀)

end PadicSections.G.ConstantFieldDescentStatement

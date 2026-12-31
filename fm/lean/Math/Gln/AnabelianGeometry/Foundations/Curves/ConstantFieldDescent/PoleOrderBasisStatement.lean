import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.LinearDisjointness

noncomputable section

open Classical

namespace PadicSections.G.PoleOrderBasisStatement

open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.ConstantFieldDescentStatement PadicSections.G.LinearDisjointness₂

def Str : Prop :=
  ∀ (k Fk : Type) [Field k] [Field Fk] [Algebra k Fk] (g : ℕ), IsAlgClosed k → IsFunField k Fk →
    IsGenus k Fk (g : ℤ) → ∀ v : HPlace k Fk,
    ∃ (W : ℕ → Fk) (od : ℕ → ℕ), W 0 = 1 ∧ Function.Injective od ∧
      (∀ j, W j ∈ LSp ((od j : ℤ) • Finsupp.single v 1) ∧
        W j ∉ LSp (((od j : ℤ) - 1) • Finsupp.single v 1)) ∧
      (∀ (N : ℕ) (f : Fk), f ∈ LSp ((N : ℤ) • Finsupp.single v 1) →
        f ∈ Submodule.span k (W '' {j | od j ≤ N})) ∧
      (∃ S : Finset k, ∀ i j, ∃ (M : ℕ) (c : Fin M → k), (∀ l, c l ∈ S) ∧
        W i * W j = ∑ l, c l • W l) ∧
      (∃ G : Finset ℕ, ∀ T : Subfield Fk, (∀ i ∈ G, W i ∈ T) → ∀ j, W j ∈ T) ∧
      (∃ j j', od j' = od j + 1) ∧
      ∀ s : Fk, ∃ r ∈ Submodule.span k (Set.range W), ∃ r' ∈ Submodule.span k (Set.range W),
        r' ≠ 0 ∧ s = r / r'

def PoleOrderBasisDescent : Prop := Str → ConstantFieldDescentOnePlace

theorem constant_field_descent_of_poleOrderBasisDescent (hKp : PadicSections.G.ThetaVarieties.PlaceDivisorFunctionFieldClause) (hS : Str) (hD : PoleOrderBasisDescent) : GxD := constant_field_descent_of_onePlace hKp (hD hS)

end PadicSections.G.PoleOrderBasisStatement

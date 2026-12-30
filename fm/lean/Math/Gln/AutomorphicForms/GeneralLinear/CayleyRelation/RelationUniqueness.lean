import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.Defs

open Filter Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.CayleyRelation

def CayleyRelationCongrFarRight : Prop := ∀ (H H' J J' : ℂ → ℂ) (m : Multiset ℂ) (σ₁ : ℝ), (∀ s : ℂ, σ₁ < s.re → H s = J s ∧ H' s = J' s) → CayleyShiftRelation H H' m → CayleyShiftRelation J J' m
def CayleyRelationMul : Prop := ∀ (H H' J J' : ℂ → ℂ) (m m' : Multiset ℂ), CayleyShiftRelation H H' m → CayleyShiftRelation J J' m' → CayleyShiftRelation (fun s => H s * J s) (fun s => H' s * J' s) (m + m')
def RelationFiniteProducts : Prop := ∀ (ι : Type) [Fintype ι] (H H' : ι → ℂ → ℂ) (m : ι → Multiset ℂ), (∀ i, CayleyShiftRelation (H i) (H' i) (m i)) → CayleyShiftRelation (fun s => ∏ i, H i s) (fun s => ∏ i, H' i s) (∑ i, m i)
def ReflectedShiftsDetermineMultiset : Prop := ∀ m m' : Multiset ℂ, m.map (1 - ·) + m.map (2 - ·) = m'.map (1 - ·) + m'.map (2 - ·) → m = m'
def ProportionalPolynomialsSameRoots : Prop := ∀ (r r' : Multiset ℂ) (c : ℂ) (X : Set ℂ), X.Infinite → (∀ s ∈ X, (r.map fun z => s - z).prod = c * (r'.map fun z => s - z).prod) → r = r'
def St_key1 : Prop := ∀ (H H' : ℂ → ℂ) (m m' : Multiset ℂ) (σ₁ : ℝ), (∀ s : ℂ, σ₁ < s.re → H s ≠ 0 ∧ H' s ≠ 0) → CayleyShiftRelation H H' m → CayleyShiftRelation H H' m' → m = m'
def St_key : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (H H' : ι → ℂ → ℂ) (m : ι → Multiset ℂ) (J J' : ι' → ℂ → ℂ) (m' : ι' → Multiset ℂ) (σ₁ : ℝ), (∀ i, CayleyShiftRelation (H i) (H' i) (m i)) → (∀ j, CayleyShiftRelation (J j) (J' j) (m' j)) →
  (∀ s : ℂ, σ₁ < s.re → ∏ i, H i s = ∏ j, J j s ∧ ∏ i, H' i s = ∏ j, J' j s ∧ ∏ i, H i s ≠ 0 ∧ ∏ i, H' i s ≠ 0) → ∑ i, m i = ∑ j, m' j

end GeneralLinearForms.CayleyRelation

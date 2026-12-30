import Gln.AnabelianGeometry.ReciprocityLaw.Statement
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {L : Type} [Field L] [NumberField L] {p n : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)

structure IsDeRhamOfWeightOne (t : AbelianCuspForms.Rep L p n) : Prop where
  geometric : ArithmeticGeometry.Model.Geometric (ArithmeticGeometry.dual t.toMonoidHom)
  pure : ArithmeticGeometry.Field.IsPure ι (ArithmeticGeometry.dual t.toMonoidHom) 1
  weights : ∀ e h, ArithmeticGeometry.Field.HasWeights (ArithmeticGeometry.dual t.toMonoidHom) e h → ∀ a ∈ h, a = 0 ∨ a = 1

def HasDeRhamConstituents (ρ : AnabelianReciprocityLaw.GaloisGroup L →ₜ* GL (Fin n) ℚ_[p]) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ) (t : ∀ i, AbelianCuspForms.Rep L p (m i)),
    (∀ i, AbelianCuspForms.Irreducible (t i) ∧ IsDeRhamOfWeightOne ι (t i)) ∧
    ∀ σ, (AnabelianReciprocityLaw.matrixOver ρ (PadicAlgCl p) σ).charpoly = ∏ i, (t i σ).val.charpoly

def DeRhamCriterion : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p n : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : AnabelianReciprocityLaw.GaloisGroup L →ₜ* GL (Fin n) ℚ_[p]), AnabelianReciprocityLaw.HasWeilNumbers ρ ↔ HasDeRhamConstituents ι ρ

end MainClauses.AnabelianReciprocity.Tower

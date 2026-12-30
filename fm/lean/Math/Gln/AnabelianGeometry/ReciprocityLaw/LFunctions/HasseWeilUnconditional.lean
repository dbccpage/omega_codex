import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.HasseWeil
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

theorem satisfiesHasseWeil {L : Type} [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]
    {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]} (h : IsAbelian ρ) (ι : PadicAlgCl ℓ ≃+* ℂ) :
    SatisfiesHasseWeil ρ ι :=
  satisfiesHasseWeil_of ArithmeticGeometry.Field.abelianVarieties.1
    (ArithmeticGeometry.Field.abelianVarieties.2 AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings).1 h ι

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.NormalisedCover

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two

theorem dyadicSpecialisations : DyadicSpecialisations := by
  intro K₀ n g l _ Φ dyadic ι z x A hz fin good sheet
  have h : NormalisedTower.Standing (Φ.fld z) l Φ := ⟨dyadic.toIsModel, le_sup_left, fin⟩
  exact ProP.Index.specialisationsExist_of h.base (fun ν => (NormalisedTower.exists_cover dyadic h ν).choose)
    A hz good (.inr sheet)

end MainClauses.AnabelianReciprocity.ProP.Two

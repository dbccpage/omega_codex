import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Covers
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.CuspCount
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.WeilPairingDuality
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Genus
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.GenusAsRank
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Jacobian
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.NonzeroLayer
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Uniqueness
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Unconditional
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Kummer

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Complements

theorem Complements.commonType : CommonType := by
  intro K _ _ X M C P G
  obtain ⟨g, hg⟩ := M.C.exists_hasGenus
  obtain ⟨G', -⟩ := (curvesOver K).generic C P M.C G
  exact ⟨g, _, M.hasType hg, (genus_eq P.curve G').trans (genus_of_hasGenus hg), encard_cusps P G⟩

theorem lawComplements : LawComplements :=
  lawComplements_of curvesOver commonType modelUnique coverExists modelOfCover
    (jacobianOfCurve_of SectionsAndComplements.Jac.Main.jacobianExists_holds curvesOver)
    (homologyIsTate_of SectionsAndComplements.Jac.Main.jacobianExists_holds curvesOver Reduction.kummer weilPairingExists)
    nonzeroLayer fun K _ _ ℓ _ => (SectionsAndComplements.Jac.faltingsHolds K ℓ).tate

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

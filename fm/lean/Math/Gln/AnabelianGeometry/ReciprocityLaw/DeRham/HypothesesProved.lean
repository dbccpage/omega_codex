import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.Main
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Homology
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingExistence
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.ModularityHypotheses
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Unconditional

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

theorem deRhamRing_holds (p : ℕ) [Fact p.Prime] :
    ∃ P : DeRhamRing p, FontaineMazur P ∧ ConstituentsAreDeRham P :=
  have h := AbelianMotives.ClassicalResults₂.WeightOneSystems.result.2.2 AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings
  exists_deRhamRing weights_zero_one_iff_abelian_varieties.1 h.1 (h.2 (AbelianCuspForms.twoAdic_hypothesis_of_shtuka_formulation AbelianMotives.ClassicalResults₂.MainTheorems₄.abelian_main_theorem_ell_two)) p

theorem homologyIsSum_holds : HomologyIsSum :=
  homologyIsSum weights_zero_one_iff_abelian_varieties.1 Jacobians.classGroups_semisimple SectionsAndComplements.Jac.Main.classGroupGlobal_holds
    SectionsAndComplements.Jac.Main.classGroupWeil_holds

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

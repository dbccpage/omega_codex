import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.UniversalCharacterTheorem
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.QuadraticLift
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.IwasawaAlgebraLift
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.LocalHomomorphism
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.QuadraticTwist
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.UltrapowerExtension
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.MeasureUniqueness
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.MeasureExistence
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.AssociatedDescent
set_option autoImplicit false

namespace ArtinAllFieldsProofs.C

theorem spec_closed : Spec :=
  Spec.holds Spec.omega_holds Spec.lift_holds Spec.local_holds Spec.twistRep_holds

theorem fixedZ_closed : FixedZ :=
  Fixed.holds Spec.omega_holds Spec.lift_holds Spec.local_holds Spec.twistRep_holds Fixed.ext_holds
    Fixed.measUnique_holds Fixed.measExists_holds Fixed.descent_holds

theorem main_of_rankOneKatzMeasure (z : ∀ {p : ℕ} [Fact p.Prime] (B : ArtinSoluble.Z.Base p), B.IsStd → RankOneKatzMeasure B) : Main :=
  main nodes_closed spec_closed fixedZ_closed z

end ArtinAllFieldsProofs.C

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.DivisorDescent
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.UniformizerExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem formMapAdditive_of (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) : FormMapAdditive :=
  formMapAdditive_of_vanishing hKa0 hAv0 hDe2 (liftedDerivationRegular_of_existsRationalUniformizer hKa0 existsRationalUniformizer_holds)
    (vanishesOnRationalForms_of_divisorRationalPlusPrincipal hAv0 hDe2 (liftedDerivationRegular_of_existsRationalUniformizer hKa0 existsRationalUniformizer_holds) divisorRationalPlusPrincipal_holds)

end PadicSections.G.Mv

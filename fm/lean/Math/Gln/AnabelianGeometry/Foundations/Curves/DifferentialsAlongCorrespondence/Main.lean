import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.ExistenceFromParts
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.LinearMapExistence
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.LinearExtension
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.ImageInRegularForms
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.UniformizerExistence
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Main02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem correspondence_differentials_of_reduction_step (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) (hAR : DerivationReductionStep) : SrA := by
  have hRg := liftedDerivationRegular_of_existsRationalUniformizer hKa0 existsRationalUniformizer_holds
  exact srA_of_srAx_srAb_de2
    (differentialsLinearMap_exists_of_formMapExtends hKa0 hAv0 hDe2 hRg
      (admissibleValuesAreFormValues_of_parts hKa0 hDe2 hRg existsRationalUniformizer_holds (derivationLiftPreservesFunctions_of_hypothesis placeDivisorFirstStatement_holds) hAR) rationalFormMapExtends_holds)
    (differentialsRegular_of_liftedDerivationRegular hKa0 hAv0 hDe2 hRg) hDe2

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem differentialsAlongCorrespondence_of_localEquations (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) (hLeR : LocalEquationAuxiliaryC) (hR2 : R2) : SrA :=
  correspondence_differentials_of_reduction_step hKa0 hAv0 hDe2
    (stated_property_of_auxiliary hAv0.2.1 hLeR hR2 (placeDivisorEleventhStatement_of jR_holds) jR_holds (relativePlaceSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds genericValuesStatement_holds))

end PadicSections.G.Mv

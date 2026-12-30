import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.Construction

noncomputable section

namespace PadicSections.G.ReductionToNormalisedValues

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem Fw_of_finite_normalised_values (hF1 : F1) (hF2 : F2) (hF3 : F3) (hZ1 : Z1) (hVal : PadicSections.G.ScaledTranslates.Val) : LevelImagesFinitelyManyEquations :=
  PadicSections.G.ReductionToRelationSpaces.Fw_of_Core (PadicSections.G.SectionFamilyStatement.core_of_fam
    (PadicSections.G.RepresentativesExistence.fam_of hF1 (PadicSections.G.Construction₂.con_of hZ1 hF2 hF3) hVal))

end PadicSections.G.ReductionToNormalisedValues

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.LowerBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.IndependentSections

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem thetaFunctionFifthStatement_of_second_fourth (hDv : Dv) (hS0a : S0a) (hS0b : S0b) : ThetaFunctionFourthStatement → S3 → ThetaFunctionFifthStatement := fun hPs hS3 =>
  PadicSections.G.IndependentSectionsStatement.Cn_of_clauses hDv hS0a hS0b hPs hS3 PadicSections.G.ThetaSectionIndependence.ind_of PadicSections.G.ThetaSectionLowerBound.low_of

end PadicSections.G.ThetaVarieties

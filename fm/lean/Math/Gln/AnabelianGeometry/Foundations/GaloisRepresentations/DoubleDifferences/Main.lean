import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LiftOfIrreducible
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Irreducibility
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem stableLiftStatement_holds (hU4 : U4) (hK1 : K1) (hC2 : C2) (hY0 : Y0) (hU0 : U0) (hD2 : D2) (hM9 : M9) (hFu : SizeBounds₂) : StableLiftStatement :=
  stableLift_of_twiceDegreeIrreducibility hU4 hK1 hC2 hY0 hU0 hD2 hM9 hFu twiceDegreeIrreducibility_holds

end PadicSections.G.LocalCurveModels

import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Reduction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LatticeSpanVanishing
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.TorsionBasis
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.NormalClosure
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Span
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem stableLift_of_twiceDegreeIrreducibility (hU4 : U4) (hK1 : K1) (hC2 : C2) (hY0 : Y0) (hU0 : U0) (hD2 : D2) (hM9 : M9) (hFu : SizeBounds₂)
    (hIr : TwiceDegreeIrreducibility) : StableLiftStatement :=
  stableLift_of_doubleDifferenceSpan hU4 hK1 hC2 (doubleDifferenceSpan_of_irreducibility (existsNormalExtensionField_holds hM9) hIr hC2 hK1 hFu) (levelZeroKernelFromTorsionBasis_holds hD2) (latticeSpanLevelZeroVanishing_holds hU4 hK1 hY0 hU0)

end PadicSections.G.LocalCurveModels

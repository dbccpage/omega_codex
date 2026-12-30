import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.Reduction
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusElement.Existence
namespace PadicSections.G.LocalCurveModels

theorem U4_of_eq (hX2 : X2) (hU0 : U0) (hU2 : U2) (hY0 : Y0) (hY1 : Y1) (hB3 : B3) (hC3 : C3) (hG4 : G4) (hT1 : T1)
    (hW1 : W1) (hN1 : N1) (hG0 : PadicSections.G.SectionDatumSenTheory.G0) (hEQ : RationalPointMapEquivariant) : U4 :=
  U4_of hX2 hU0 hU2 hY0 hY1 hB3 hC3 hG4 hT1 hW1 hN1 (existsFrobeniusOfDegreeTwoMul_holds hG0) hEQ
end PadicSections.G.LocalCurveModels

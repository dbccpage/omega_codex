import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunction.Factorisation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.QuotientByLinearFactor
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem U8_of (hG : G1) (hL : L1) (hN : N1) : U8 :=
  LtL_U8_A_u8_of (chordFunctionClassFormula_of_factorisation hG (chordFunctionFactorisation_of_unit_root hL hN boundedSeriesUnitCriterion_holds weierstrassPreparationDegreeOne_holds))

end PadicSections.G.LocalCurveModels

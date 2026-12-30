import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Reduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Part02
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Part03
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem O1_of (hL0 : L0) (hL1 : L1) (hL2 : L2) (hL3 : L3) : O1 :=
  chordModules_of_identity_of_shift_of_splitting hL0 hL1 hL2 (chordIdealIdentity_holds hL3) (chordPointShift_holds hL3) chordProductSplitting_holds

end PadicSections.G.LocalCurveModels

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.ExtensionKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.Level
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.StabilizerAutomorphisms

namespace ProPGrothendieck.IR
theorem cuspidalActionCriterion_holds : CuspidalActionCriterion := by
  intro p _ P k _ _ _ hp hP hk Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 I r u
  have a := k5_of sk_holds levelsDetermineUnderLargerGroup_holds oneLayerGivesAllLayers_holds₂ (z1_of centralizerFiniteOrderOnHomology_holds (centralizerDescentStep_of hg_holds) (irreducibleLayerChain_of torsionPointsOffHypersurfaceGenerate_holds y_Y1 y_Y2 y_G3 y_G4 y_T2 (r3_of t3_holds) (smallLayersNoCommutingPowers_of_projective projectivePGroupCommutingPowers_holds))) y_IF p P k hp hP hk Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 I r u
  have b := k6_of sk_holds finitelyFixedComplexBases_holds p P k hp hP hk Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 I r u
  exact ⟨fun h => a h.1 h.2, fun h => ⟨(b h.1).1, (b h.1).2 h.2⟩⟩
end ProPGrothendieck.IR

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.FreeSheet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.RatiosPreserved

namespace ProPGrothendieck.HyperbolicCurves
theorem g3_of (kp : ProPGrothendieck.HyperbolicCurves.DiscClassesNotFinitelyGenerated) (gp2 : ProPGrothendieck.HyperbolicCurves.GenericZerosParallelPair) : ProPGrothendieck.HyperbolicCurves.G3 := (fun _ => g3_main (fun {p} _ {X Y} A => movingPointOftenUnlike_of (discNotFiniteUnionAlike_of kp) p X Y.odd Y.Q A) formHyperplaneNotDescend_holds) gp2
theorem g3_holds : G3 := g3_of primitivesFromValuesAndPairing_holds genericZerosParallelPair_holds
end ProPGrothendieck.HyperbolicCurves

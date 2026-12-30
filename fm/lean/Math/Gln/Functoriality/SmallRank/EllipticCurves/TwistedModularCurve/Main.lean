import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DeterminantOnDisc
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularExistence
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularTorsion
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.FundamentalCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.ShapesUnramifiedExtension
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.FlatShapes
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.CongruentSupersingularCurves
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.CurveFromLocalConditions
namespace TotallyRealModularity
theorem P.globalCurveWithFlatShapes_holds : P.GlobalCurveWithFlatShapes :=
  have f := P.fac P.divisionPolynomialRootTorsion_proof
  have e := P.exp' f
  have n := P.nrm P.divisionPolynomialRootTorsion_proof
  P.glob2Of n (P.dat (P.der f e P.two) P.unr) P.ssD P.unr (P.krasner_step P.divisionPolynomialRootTorsion_proof e n) (P.sgn n (P.monodromySquareDet_of_square P.sq)) (MoretBaillyTheory.redI P.unr)
    P.ss P.alg P.om2
theorem curveA2 : CurveA2 := P.flatAuxiliaryCurveImplication_holds P.globalCurveWithFlatShapes_holds MoretBaillyTheory.yq
theorem shapeF : ShapeF := P.shapeF (P.shP P.kill) (P.shL P.kill P.om2)
end TotallyRealModularity

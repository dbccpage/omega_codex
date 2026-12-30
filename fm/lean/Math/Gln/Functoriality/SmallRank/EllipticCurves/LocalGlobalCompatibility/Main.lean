import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConjugateBadPlaces
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.IndependentPowerResidues
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FieldChoice
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.BaseChange
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Congruence
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.PositiveDegreeEigenvalues
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Temperedness
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SphericalEigenvalues
namespace ModularityOverCMFields
open Z in
theorem loc4Of (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2)
    (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) : Loc4Of :=
  loc4Of' kg ki kHOf_holds (fldZOf hc) (baseChangeCMReduction_of_In I) congruence_reduction eigenvalueReduction_holds (inertiaTrivialSphericalOrSteinberg_of S C psU) S bw x2 tb w0 wt ex fa
end ModularityOverCMFields

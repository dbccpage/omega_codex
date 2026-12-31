import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.CrystallineLefschetz
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.AuxiliaryPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Main02
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
namespace EllipticTateModule
theorem L.sel : T.SplitPrimesBoundedPPart := EllipticTateModule.sel L.cheb
theorem L.big : T.EllipticBigImage₃ := EllipticTateModule.big L.cheb WeilDeligneTheory.hermite L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.ordinaryUnramifiedQuotient_holds L.fiveTorsionSplitOrdinary_holds rec ine L.sel dck
theorem setup_coh (hc : UnitarySimilitudeShimura.HasCoh) : TotallyRealModularity.Setup :=
  have hR := frobeniusSqrtAndRootsOfUnity_of_inertia ine
  setup_of
    (auxiliaryChoices_nondihedral MoretBaillyTheory.twistedModularCurvePoint_holds L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.big (fullImagePersists_of L.existenceProperty L.tateDeterminantCyclotomic_holds ine dck adequate₂) L.sel ine psi (theta (gw L.cheb) ine)
      (e1s L.pm L.n3 ta L.existenceProperty L.goodReductionBasics₂ L.tateDeterminantCyclotomic_holds L.ordinaryUnramifiedQuotient_holds L.fiveTorsionSplitOrdinary_holds ine) (li1 ine) (li2 ine) hR (v2 L.cheb L.existenceProperty L.tateDeterminantCyclotomic_holds))
    (auxiliaryChoices_dihedral L.cheb L.existenceProperty L.goodReductionBasics₂ L.tateDeterminantCyclotomic_holds (dihedralTateInducedCM_of_ordinary_of_splitPrimes L.cheb L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.ordinaryUnramifiedQuotient_holds L.fiveTorsionSplitOrdinary_holds rec ine L.sel) (monomialImageBigPersists_of ine) L.sel ine hR)
    (fin (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds uni' (crys hc L.cheb weierstrassProjectiveModel_holds L.pm L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.n2) du'
      (monomialImageBigPersists_of ine) (seed ine) ine)
    br L.sel hR L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ du'
end EllipticTateModule

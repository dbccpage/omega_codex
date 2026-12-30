import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.SpecialisationMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.QuasiInverse
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.DegreeLocallyConstant
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.MultiplierSectionBound
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ClosedConditionsOnPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.ObjectsAtPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.PositiveMultiplierIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.FlatClosure
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.StrataDifferentials
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.SuperspecialNeighbourLines
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Functoriality.SmallRank.Schemes.Correspondences.RationalPointsReducedSubschemes
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.ValuationRingPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusFinite
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.AmbientScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.SpecialFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.BasicLocus
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InfiniteLevelPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.SpecialFibreIsogenies
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.IsomorphicIsogenies
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.LatticesFrobeniusSection
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.OrdinaryConjugatePlace
namespace MiddleDegreeVanishing.HeckeCorrespondence.Done
open MiddleDegreeVanishing.LocDone MiddleDegreeVanishing.SG.Done
theorem objAt' : ObjAt := objAt object_baseChange_holds₂ shEx localIsogenyCalculus_holds height rkCalc
theorem cjEx' : HeckeCorrespondenceExists₃ := heckeCorrespondence_exists_of_closure localIsogenyCalculus_holds closed_homProperty_representable_finite multiplierConditionClosed_holds₂ killsKernelIsClosed_holds₂ objAt' isogMult levelStructureCalculus_holds₃ atwOf qiLoc
theorem cjPts_of (d : IsogenyLatticeDictionary₂) : HeckeCorrGeometricPoints := heckeCorrGeometricPoints_of d objAt' relCalc act entry levelStructureCalculus_holds₃
theorem corLoc_of' (d : IsogenyLatticeDictionary₂) (p : HeckeCorrLegsProper) (e : HeckeCorrLegsFiniteEtale) (f : HeckeCorrTopLegsIso) (r : ReductionSystemExists) (fe : FEx) (fo : KernelConditionOpenAtOrdinary) (oc : OrdinaryCMPoints₃) : CorLoc := by
  have co := heckeCorrIntegralPoints_of_proper_of_finiteEtale₂ p e
  have os := ordSymC r reductionSystemAtPlace_holds nilCalc objAt' levelStructureCalculus_holds₃
  have se := strEq objAt' localIsogenyCalculus_holds rkCalc nilCalc cloPts os
  have sm := strMem objAt' cloPts se nilCalc os
  have ga := infiniteLevelPoints_geometry d (cjPts_of d) co objAt' levelStructureCalculus_holds₃ relCalc
  have gb := basicLocusGeometry_of_superspecialFinite objAt' cloPts se nilCalc os ga latT rSysEq finTyp superspecialFinite_holds nonSuperspecialNeighbour_holds localIsogenyCalculus_holds.atPlace₃
  have gf := frobeniusGeometry_of_recognition localIsogenyCalculus_holds nilCalc rkCalc frobenius_twist_calculus frobenius_twist_over_field reductionSystemAtPlace_holds rSysEq latT objAt' sm ga co
  exact corLoc_of cjEx' co r sm ga gb (frobeniusCentralElementExist_of reductionSystemAtPlace_holds rSysEq latT ga fe co f) gf
    (geoL localIsogenyCalculus_holds frobenius_twist_over_field lines gf objAt' sm (lineMat lines objAt') lineCurve lineDim co gb p fibDim trCalc infFib se cloPts)
    (superspecialCodimFour_of_heckeCorrLegsProper lenDim sm ga gb gf reductionSystemAtPlace_holds rSysEq latT (cjPts_of d) cloPts (frF localIsogenyCalculus_holds height objAt') objAt' localIsogenyCalculus_holds.bc fo secLen p)
    reductionSystemAtPlace_holds oc cloPts
end MiddleDegreeVanishing.HeckeCorrespondence.Done

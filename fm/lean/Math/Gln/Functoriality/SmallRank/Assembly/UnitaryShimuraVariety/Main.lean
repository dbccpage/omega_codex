import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.CanonicalLifts
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Existence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.GoodPlaces
namespace UnitaryShimuraModels
theorem Done.perEx : PerEx :=
  periodExists_of_hypotheses Done.per Done.uniformisationExists_holds₂ Done.unSurj Done.unIff Done.entry Done.levelStructureCalculus_holds₂ Done.relCalc Done.moduliObjectBaseChange_holds
theorem shVar : UnitarySimilitudeShimura.ShVar := Done.shVar_of'' divisionAlgebraDatumExists_holds pelDatumDictionary_holds₂ Done.perEx
end UnitaryShimuraModels

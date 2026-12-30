import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Main
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.DataTransfer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Main
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Symmetry
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Extension
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.ExtensionExistence
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.LargeSets
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.UncountablePlaces
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FromGeneratorBound

noncomputable section

namespace PadicSections
namespace G
namespace LimitsAndFiniteClasses

open FrattiniFrame GeneralFamilyTypeFiniteness

theorem lim_holds (hLay : LimitLayers.AllLimitLayers) : PrimeCharFamilyLimitStatement :=
  LimitLayers.lim_of (InducedSubfieldIso.d2_of FunctionFieldTransportProof.transportAlongIsomorphisms_holds) LimitIsoSymmetry.symm_holds
    (UltraproductLimitExtension.ext_of ExtensionExistence.extEx_holds) ExtensionExistence.extEx_holds hLay

theorem big_holds (hC : NewPointExtension.NewPointsIsomorphicLimits) (h1 : LimitDataExistence₂.UltralimitFirstPropertyForAll) (h3 : LimitDataExistence₂.UltralimitThirdPropertyForAll)
    (hE : LimitDataExistence₂.UltraproductEmbeddingProperty) (hX : LimitDataExistence₂.UltralimitExistenceForAll) : LargeSetsProperty :=
  LargeExtensionCount.big_of LimitPlacesUncountable.limit_places_uncountable hC (LimitDataExistence₂.limEx_of h1 h3 hE hX)

theorem fin0_holds (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hGen : GeneratorCountBound.TopologicalGeneratorBound) (hRk : FrattiniQuotientBounds.PicardTorsionOrderBound) :
    FiniteClassesAtLevelZero :=
  LevelZeroFinitenessTotal.finiteClassesAtLevelZero_of_levelZeroFiniteness (FrattiniQuotientOrderProof.levelZeroFiniteness_of_generator_and_torsion_bounds hOp hGen hRk)

end LimitsAndFiniteClasses
end G
end PadicSections

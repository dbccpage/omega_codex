import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.OuterActionFactoring.Part03
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniKernelCharacters
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Main

namespace PadicSections
namespace G

theorem innerAction_of_generic_place_unique (hFG : GaloisGroupProLFinitelyGenerated) (hJ0 : LiftConjPreservesCharVanishingOnJ) (hGal : TowerGaloisProperty)
    (hIo : TowerEmbeddingExists) (hPt : TowerPlacesOverPoints) (hLim : TowerReductionExists) (hC3 : ConstantReductionRankOne)
    (hEta : GenericPointPlaceUnique) (hFun : BaseChangeCurveIsFunctionField) : TrivialLiftActsInner :=
  innerAction_of_split_frattini hFG (conj_lift_fixes_characters_on_kernel hIo hEta hFun) hJ0 hGal (automorphismExtension_of_embedding_of_points hIo hPt) hLim hC3

end G
end PadicSections

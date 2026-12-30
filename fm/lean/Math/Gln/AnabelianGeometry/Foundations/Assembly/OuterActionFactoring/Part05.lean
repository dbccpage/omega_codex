import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.OuterActionFactoring.Part04
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.GaloisFixedFieldInTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniVanishingCharacters
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.GenericPlaceUnique
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.FrobeniusOnInertia

namespace PadicSections
namespace G

theorem frattini_liftConjPreservesCharOnJ_of_towerEmbeddingExists (hIo : TowerEmbeddingExists) : LiftConjPreservesCharOnJ :=
  conj_lift_fixes_characters_on_kernel hIo generic_place_unique baseChangeCurveIsFunctionField_holds

theorem innerAction_of_embedding_of_points (hIo : TowerEmbeddingExists) (hPt : TowerPlacesOverPoints) (hLim : TowerReductionExists)
    (hC3 : ConstantReductionRankOne) (hFg : TowerGroupTopologicallyFG) : TrivialLiftActsInner :=
  innerAction_of_generic_place_unique (proLFinitelyGenerated_and_towerGaloisProperty hIo hLim hC3 hFg).1
    (conj_lift_fixes_characters_trivial_on_kernel (automorphismExtension_of_embedding_of_points hIo hPt)) towerGaloisProperty_main hIo hPt hLim hC3
    generic_place_unique baseChangeCurveIsFunctionField_holds

end G
end PadicSections

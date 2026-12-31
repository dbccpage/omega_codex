import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.EmbeddingFromDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.Descent
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.InertiaAndParameters
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.V

theorem towerEmbeddingExists_of_goodReduction (hSet : RankOneOverPlace) (hC3 : ConstantReductionRankOne) (hBase : BaseReductionDatum)
    (hDown : UnramifiedLTowerHasGoodReduction) (hUnr : TrivialInertiaIffUnramified) : TowerEmbeddingExists :=
  towerEmbedding_of_descent hSet hC3 (unramifiedExtensionDescent_of_goodReduction hSet hC3 hBase hDown hUnr)

theorem towerEmbedding_of_reduction_inputs (hgen : GenusInvariantUnderConstantExtension) (hRP : Api_RedPlace5G.{0})
    (hRU : Api_RedUnit5G.{0}) (hBase : BaseReductionDatum) : TowerEmbeddingExists :=
  towerEmbeddingExists_of_goodReduction rank_one_over_place (constantCurve_goodReduction_of_genus_invariant hgen hRP hRU) hBase unramifiedTowerHasGoodReduction_holds trivial_inertia_iff_unramified

end G
end PadicSections

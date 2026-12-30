import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.FibreIndex
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Finiteness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.PlaceConjugacy

noncomputable section

namespace PadicSections
namespace G

open B

theorem GrdOne2AbvFib_holds : RingsAboveCorrespondToCosets := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN hle W hW
  have := hN
  have := GenBCResConj.isGalois_proEllTower k₁ L A l (Set.range S)
  exact grdOne2AbvFibG_card N (grdOneH0 (l := l) N) (Subgroup.isClosed_topologicalClosure _)
    (grdOne2R4Fin_leLayerGroup N) (ringOverBase_comm N) hle W

end G
end PadicSections

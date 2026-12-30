import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.DecompositionInertiaSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

namespace PadicSections
namespace G

open B

theorem GrdR1Glue_main (hP : ProfiniteImageBoundFromOpenQuotients) (hF : DecompositionImageBoundFiniteLayer) : DecompositionImageCardLe := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW N hN gW hgood
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  exact hP (towerGaloisGroup₂ k₁ L A l (Set.range S)) (grdOneH N) (grdOneH0 (l := l) N)
    (grdOneD W ⊓ grdOneH N) (l ^ (2 * gW.toNat)) (GrdR1Grp_open N) (GrdR1Grp_closed N)
    (GrdR1Grp_le N) (GrdR1Grp_normal N) inf_le_right
    (fun U hU h1 h2 h3 => hF hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N hN gW
      hgood U hU h1 h2 h3)

end G
end PadicSections

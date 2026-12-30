import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Defectless
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ConstantPoints
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.EmbeddingPoint

noncomputable section

namespace PadicSections
namespace G

open PadicSections.V

theorem constantCurve_goodReduction_of_genus_invariant (hgen : GenusInvariantUnderConstantExtension) (hRP : Api_RedPlace5G.{0})
    (hRU : Api_RedUnit5G.{0}) : ConstantReductionRankOne := by
  intro k Om _ _ _ _ O hset hkO hsurj L _ _ _ hres hL F _ _ _ hc hli htop
  obtain ⟨G, hG, hND, hgauss⟩ :=
    constantCurve_gauss_goodReduction hgen k Om O hset.1 hkO hsurj L hres hL F hc hli htop
  refine ⟨G, hG, hND, hgauss, ?_, ?_⟩
  · intro xi P hP W hW
    exact reduction_embedding_point hRP hRU hset hkO hsurj hres hL hc hli htop G hND hG xi P hP W hW
  · intro P Q hPQ
    exact reduction_constant_point hkO hres hL hc hli htop G hG P Q hPQ

end G
end PadicSections

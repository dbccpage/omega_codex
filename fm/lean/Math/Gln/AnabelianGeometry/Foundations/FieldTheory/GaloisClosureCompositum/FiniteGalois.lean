import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.CompositumGalois
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.CompositumFinite

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem compositumFiniteGalois_holds : CompositumFiniteGalois := by
  intro p K' _ K2 k _ _ y hb
  obtain ⟨hp, hk, hch, hfun, hfd, hy, hsep⟩ := hb
  refine ⟨1, le_rfl, fun n _ k3 _ _ hk3 hF3 => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hF3 (not_isFunField_constantExtension_zero K2 p k3 hk3)
  exact ⟨finiteDimensional_compositum_of_isSeparable K2 k y p n hfun hsep, compositumAdjoin_gal K2 k y hk hch hn hsep k3 hF3⟩

end KummerReductionSourceData
end G
end PadicSections

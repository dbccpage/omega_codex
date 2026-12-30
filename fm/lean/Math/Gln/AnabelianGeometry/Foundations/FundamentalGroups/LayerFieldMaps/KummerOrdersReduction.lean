import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.KummerCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.PlaceBijection
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence

noncomputable section

namespace PadicSections
namespace G

open B

theorem kummerPartnerOrderCoprime_of (hS : LayerConstantsFunField) : KummerPartnerOrderCoprime := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hH hK hb hA hL H hO bH hW h h'' hKu
    E D'' hE hD'' V hnE
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id hH
  have hO' := partnerSubgroup_isOpen al H hO
  obtain ⟨-, -, -, f1⟩ := hS p l k L A hp hl hlp hs H hO
  obtain ⟨-, -, -, f2⟩ := hS p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hO'
  obtain ⟨W, hWV⟩ := layerPlaceBijection_surj hs.2.2.2.2.1 H V
  obtain ⟨V₀, h1, h2⟩ := hW W
  have e0 : V₀ = V := layerPlaceBijection_ext (h1.symm.trans hWV)
  subst e0
  obtain ⟨t, ht⟩ := PadicSections.V.Sec4RUnifB_unif _ _ f1 V₀
  obtain ⟨t', ht'⟩ := PadicSections.V.Sec4RUnifB_unif _ _ f2 (bH V₀)
  obtain ⟨u, hu⟩ := hA.2.2 H hO
  have hm := hu h h'' hKu W V₀ (bH V₀) t t' (E V₀) (D'' (bH V₀)) h1 h2 ht ht' (hE V₀ t ht)
    (hD'' (bH V₀) t' ht')
  intro hd
  apply hnE
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd ⊢
  rw [hd, eq_comm] at hm
  exact (Units.mul_right_eq_zero u).1 hm

end G
end PadicSections

end

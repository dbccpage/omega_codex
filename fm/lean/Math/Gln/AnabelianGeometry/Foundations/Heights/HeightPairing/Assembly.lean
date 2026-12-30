import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.Adjoint
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.AdjointOfInclusions

noncomputable section

open Classical

namespace PadicSections.G.HomAdjointAssembly

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointsAlgebraicOverParameter PadicSections.G.HeightSwapNeg PadicSections.G.AdjointHomCalculus PadicSections.G.AdjointInclusions

theorem heightPairing_of_transcendental_moved (hFx : FxP) (hHt : HeightStatement) (hHtp : HeightAdditiveOnProducts) : AdjointClosedUnderOperations := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' h'' T T' T'' hT hT' hT''
  exact ⟨fun u hu τ y y' hy he => keep hFx hp hU hT hT' hu τ y y' hy he,
    fun u u' H => ad_symm hFx hHt hp hU hT hT' H,
    fun u w u' w' Hu Hw => ⟨ad_add hFx hHt hp hU hT hT' Hu Hw, ad_neg hFx hHt hp hU hT hT' Hu⟩,
    fun u u' w w' Hu Hw => ad_comp hFx hp hU hT hT' hT'' Hu Hw, ad_id hHt hp hU hT,
    ad_inl hHt hHtp hp hU hT hT', ad_inr hHt hHtp hp hU hT hT'⟩

end PadicSections.G.HomAdjointAssembly

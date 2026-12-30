import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.Count
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.AffineUniquenessStatement
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.MonicModel
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.PlaceAtInfinityUnique
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoFixedPlaces.AffineUniqueness

noncomputable section

namespace PadicSections
namespace G

theorem kloostermanCurvePlaces_of_unique (hU : KloostermanAffinePlaceUnique) : KloostermanCurvePlaces := by
  intro k _ _ _ N hN c hc Y _ _ z y hz hrel hgen
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hab
    obtain ⟨V, hV⟩ := KloostermanAffinePlaceExists.exists_place_at_affine_point N hN c a b ha hab z y hz hrel
    exact ⟨V, hV, fun W hW =>
      hU k N hN c hc Y z y hz hrel hgen a b ha hab W V hW.1 hW.2 hV.1 hV.2⟩
  · intro V hzV hziV
    exact KloostermanPlaceResidue.main N c z y hz0 hrel hgen V hzV hziV
  · obtain ⟨V, hV⟩ := exists_place_notMem_of_transcendental (k := k) z hz
    exact ⟨V, hV, fun W hW => KloostermanPolePlaceUnique.uniq N hN c z y hz hrel hgen W V hW hV⟩

theorem kloostermanFixedPlaces_of_affinePlaceUnique (hU : KloostermanAffinePlaceUnique) : KloostermanFixedPlaces :=
  KloostermanFixedPlaceCount.main (kloostermanCurvePlaces_of_unique hU)

theorem kloostermanFixedPlaces_holds : KloostermanFixedPlaces := kloostermanFixedPlaces_of_affinePlaceUnique kloostermanAffinePlaceUnique_holds

end G
end PadicSections

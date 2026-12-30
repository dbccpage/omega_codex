import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerResidueUnramifiedOffCuspPlaces_of_fixedPlaces (hF : ResidueFixedPlaceBelowCuspPlace) : LayerResidueUnramifiedOffCuspPlaces := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy N hN w hw hc hnot
  ext σ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hσ
    by_contra h1
    exact hnot (hF hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN σ h1 w hw hc hσ.1)
  · rintro rfl
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp

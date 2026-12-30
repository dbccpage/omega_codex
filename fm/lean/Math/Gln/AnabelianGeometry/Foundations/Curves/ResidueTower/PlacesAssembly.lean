import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.CuspPlaceDefs

noncomputable section

namespace PadicSections
namespace G

open B

theorem residueTowerPlaces_of_short (hY : CuspGroupStabilizesResiduePlace) (hI : CuspResiduePlacesDistinct)
    (hU : LayerResidueUnramifiedOffCuspPlaces) : LayerResidueUnramifiedOffPlaces := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  choose y hy using hY hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt
  let Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    fun i => ⟨(y i).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))),
      (hy i).2.1, (hy i).1⟩
  have hinj := hI hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy
  refine ⟨Sb, fun i j h => hinj (congrArg Subtype.val h), fun N hN => ?_⟩
  have e : Set.range Sb = {x | ∃ i, x.1 = (y i).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)))} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi.symm⟩
  rw [e]
  exact hU hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN

end G
end PadicSections

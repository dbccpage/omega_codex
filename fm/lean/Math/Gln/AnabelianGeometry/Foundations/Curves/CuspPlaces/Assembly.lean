import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.Defs
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_reducedCuspPlace_of_residueTower (h : CuspGroupStabilizesResidueFieldPlace) : CuspGroupStabilizesResiduePlace := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro i
  obtain ⟨Y, hY1, hY2, Wp, hWp, hK⟩ := h hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt i
  obtain ⟨y, hy⟩ := exists_valuationSubring_comap_eq₁₁
    (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))) Y
  have hc : y.comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)))
      = Y.comap (grdOneLM W) := by
    rw [← hy]; rfl
  refine ⟨y, ?_, ?_, Wp, hWp, fun σ hσ a => ?_⟩
  · rw [hc]; exact hY1
  · intro c
    rw [hc]; exact hY2 c
  · have e : ∀ b : W, grdOneRed W b ∈ y ↔ IsLocalRing.residue W b ∈ Y := by
      intro b; rw [← hy]; rfl
    rw [e, e]
    exact hK σ hσ a

end G
end PadicSections

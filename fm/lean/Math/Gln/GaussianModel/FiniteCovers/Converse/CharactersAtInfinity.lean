import Gln.GaussianModel.FiniteCovers.Converse.Boxes.Main
import Gln.GaussianModel.FiniteCovers.Converse.TowerConstruction.Main
import Gln.GaussianModel.FiniteCovers.Converse.Directions.Main
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Main
import Gln.GaussianModel.FiniteCovers.Converse.Tubes.Main

namespace FiniteCoverTheory.Stage
open GaussianFoundations Converse

theorem fewCharacters {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z) {ι} (h : IsInfinite S.E.toCover ι)
    (K : Coords S.T.galois S.T.InClass) : K.FewCharacters (ι.comp toWeil) := by
  obtain ⟨L', _, _, _, P, a, -, b, c, d⟩ := S.exists_scene h
  have e : P.T.InClass = S.T.InClass := by unfold SlidingFunctions.Tower.InClass; rw [c, d]
  revert K
  rw [← a, ← b, ← e]
  exact fun K => (Boxes.hasCommon K).fewCharacters

end FiniteCoverTheory.Stage

import Gln.GaussianModel.FiniteCovers.Averages.Values.Main
import Gln.GaussianModel.FiniteCovers.Diffusion.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Main

namespace FiniteCoverTheory.Stage
open GaussianFoundations GaussianFoundations.Motives

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z)

instance : HasLieCurves S.T := S.hasLieCurves fun Z' _ q => by
  obtain ⟨ι, i⟩ := S.exists_infinite
  obtain ⟨L', _, _, _, P, e, r⟩ := S.exists_plane q (Linear.lie Z') (q.hom.comp (ι.comp toWeil)) fun u => (q.pos_hom _).trans (i.pos_toWeil u)
  have := r.hasInfinity ⟨q.hom.comp ι, funext r.cls ▸ completes_cls i (P.eventually_good.mono fun p => (r.good_iff p).1), e⟩
  exact ⟨P.ι, r.energy ▸ P.noDiffusion⟩

example : LieValues S.T ∧ LieThickStripFlagValues S.T := ⟨inferInstance, inferInstance⟩

end FiniteCoverTheory.Stage

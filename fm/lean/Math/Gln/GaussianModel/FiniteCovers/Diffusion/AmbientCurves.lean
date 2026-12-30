import Gln.GaussianModel.FiniteCovers.Diffusion.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Main

namespace FiniteCoverTheory.Stage
open GaussianFoundations GaussianFoundations.Motives

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} [Linear Z'] {S : Stage L Z} {q : Onto Z Z'} {Λ : Local Z'}

theorem HasClasses.noDiffusion (h : S.HasClasses q Λ) (g : Λ.IsGlobal) : HasNoDiffusionPart (S.curve q (Linear.lie Z')).energy Λ.ι := by
  obtain ⟨L', _, _, _, P, e, r⟩ := S.exists_plane q (Linear.lie Z') Λ.ι Λ.pos_ι
  obtain ⟨ι, c, k⟩ := g
  have := r.hasInfinity ⟨ι, c.congr (Λ.eventually_good.mono fun p m => r.cls p ▸ (h.cls p m).symm), e.trans k⟩
  exact r.energy ▸ e ▸ P.noDiffusion

variable (S q) in
theorem exists_noDiffusion : ∃ ι, HasNoDiffusionPart (S.curve q (Linear.lie Z')).energy ι := by
  obtain ⟨ι, i⟩ := S.exists_infinite
  obtain ⟨L', _, _, _, P, e, r⟩ := S.exists_plane q (Linear.lie Z') (q.hom.comp (ι.comp toWeil)) fun u => (q.pos_hom _).trans (i.pos_toWeil u)
  have := r.hasInfinity ⟨_, funext r.cls ▸ completes_cls i (P.eventually_good.mono fun p => (r.good_iff p).1), e⟩
  exact ⟨P.ι, r.energy ▸ P.noDiffusion⟩

end FiniteCoverTheory.Stage

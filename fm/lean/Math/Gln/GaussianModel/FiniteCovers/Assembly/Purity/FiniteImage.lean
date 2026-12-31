import Gln.GaussianModel.FiniteCovers.MainStatements
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Main
import Gln.GaussianModel.FiniteCovers.Rigidity.Main
import Gln.GaussianModel.FiniteCovers.Diffusion.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.FrobeniusClasses

namespace FiniteCoverTheory.Join
open GaussianFoundations

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} [Linear Z'] {S : Stage L Z}

instance : FiniteCoverConverse.HasInfinite := ⟨Stage.exists_infinite⟩

theorem exists_plane {ι} (i : IsInfinite S.E.toCover ι) (q : Z.Hom Z') : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (P : Plane L' Z'),
    P.ι = q.1.comp (ι.comp toWeil) ∧ S.HasClasses (.ofHom q) P.toLocal ∧ P.IsGlobal ∧ P.HasInfinity := by
  obtain ⟨L', _, _, _, P, e, h⟩ := S.exists_plane (.ofHom q) (Linear.lie Z') (q.1.comp (ι.comp toWeil)) fun u => (q.pos_map _).trans (i.pos_toWeil u)
  have global := (h.hasClasses q.map_real).isGlobal i (DFunLike.congr_fun e)
  exact ⟨L', _, _, _, P, e, h.hasClasses q.map_real, global, h.hasInfinity global⟩

instance : FiniteCoverConverse.NoLegs where
  out R i algebraic a := by
    obtain ⟨Z', _, q, R, rfl, -⟩ := exists_quotient (d := 0) R 1
    obtain ⟨_, _, _, _, P, e, classes, -, _⟩ := exists_plane i q
    rw [isAlgebraic_comap, ← e] at algebraic
    obtain ⟨R', ind⟩ := exists_induced R
    have a' := ind.weight.trans a
    have h := P.hasRules P.noDiffusion algebraic (absurd a)
    have h' := P.hasRules P.noDiffusion (ind.isAlgebraic algebraic) (absurd a')
    have pure := classes.isPure ind.real h'.isRational (h'.isIntegral a') (h'.isBounded a') (h'.notIsolated a' ind.real)
    exact (classes.finite_range ⟨h.isRational, h.isIntegral a, ind.isPure pure⟩ a).subset (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)

end FiniteCoverTheory.Join

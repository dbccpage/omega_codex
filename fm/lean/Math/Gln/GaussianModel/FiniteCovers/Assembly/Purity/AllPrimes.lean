import Gln.GaussianModel.FiniteCovers.Assembly.Purity.FiniteImage
import Gln.GaussianModel.FiniteCovers.Assembly.Purity.UnramifiedPlanes
import Gln.GaussianModel.FiniteCovers.GenericPrime.IntegralTraces
import Gln.GaussianModel.FiniteCovers.CostFunction.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.Main

namespace FiniteCoverTheory.Join
open GaussianFoundations

instance [FiniteCoverConverse.PureIntegers] : FiniteCoverConverse.EveryPrime where
  out {_ _ _ _ _ Z' _ S ι q Λ R} i true eq algebraic := by
    obtain ⟨d, π, -, gauss⟩ := S.exists_gauss
    obtain ⟨Y, _, r, f, rfl, ker⟩ := exists_above q (Linear.lie Z') π
    obtain ⟨_, _, _, _, P, P', e, covers, ⟨_, h⟩, _, (h' : S.Realises (.ofHom (f.comp r)) _ _)⟩ :=
      S.exists_planes (.ofHom r) (.ofHom f) (Linear.lie Y) (Linear.lie Z') (r.1.comp (ι.comp toWeil)) fun u => (r.pos_map _).trans (i.pos_toWeil u)
    have e' u : P'.ι u = f (r (ι (toWeil u))) := (covers.ι u).trans (by rw [e]; rfl)
    have global := (h.hasClasses r.map_real).isGlobal i (DFunLike.congr_fun e)
    have := h.hasInfinity global
    have classes := h'.hasClasses (f.comp r).map_real
    obtain ⟨χ⟩ := gauss _ (.ofHom r) _ ker (h.hasClasses r.map_real) global
    obtain ⟨Q, rfl, c⟩ := TrueClasses.exists_plane (q := .ofHom (f.comp r)) true h'
    obtain ⟨infinity, cheap⟩ := keeps_infinity c (eq.trans (DFunLike.ext _ _ e').symm)
    replace infinity := infinity (h'.hasInfinity (classes.isGlobal i e'))
    replace cheap := cheap (covers.legsAreBounded_of_covers f.map_real (Cost.legsAreBounded_of_hasRate χ P.noDiffusion (P.noDiffusion.hasRate (C := P.M.toCurve))))
    obtain ⟨R', ind⟩ := exists_induced R
    obtain ⟨_, weil⟩ := true.weilAt classes Q.lie (FiniteCoverConverse.PureIntegers.out i ((isAlgebraic_comap R' _).2 (eq ▸ ind.isAlgebraic algebraic)))
    have t := Q.isTamed_of_integral Q.noDiffusion (ind.isAlgebraic algebraic) (fun _ => cheap) ind.real <| weil.mono fun p h => by
      rw [Rep.tr, Matrix.trace_eq_sum_roots_charpoly]
      exact .multiset_sum fun α m => ((h _ ⟨1, one_pos, by rw [pow_one]⟩).2 α m).1
    have pure := t.conj_eq (weil.mono fun p h z k α m => ((h z k).2 α m).2)
    exact (Q.hasRules Q.noDiffusion algebraic fun _ => cheap).isRational.imp fun E => .imp_right fun tr p g z k =>
      ⟨tr p g z k, fun α m => ⟨ind.isIntegral t.isIntegral p g z k α m, ind.pure (pure p g) z k α m⟩⟩

end FiniteCoverTheory.Join

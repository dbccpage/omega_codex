import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusExistence
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.LawInCovers

namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives Filter
open QuaternionForms (WeilReal)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {ι : WeilReal →ₜ* Z} {Fr Fr' : Nat.Primes → Z}

namespace Stage
variable {S : Stage L Z} {q : Onto Z Z'} {Λ : Local Z'}

theorem isConj_frob [Integers.Large L] (good : ∀ᶠ p in cofinite, ∀ u ∈ S.T.inertia p, q u = 1) :
    ∀ᶠ p in cofinite, ∃ z, LanglandsGroupTheory.IsFrobenius S.E.toCover p z ∧ IsConj (q z) (q (S.T.cls p)) := by
  refine (Integers.exists_of_likely ((LanglandsGroupTheory.likely_isFrobenius S.E.toCover).and (Integers.likely_of_ae
    (Q := fun x => S.E.θ x ∈ S.E.act.periods x.2 ∧ IsConj (q (S.T.cls x.1)) (q (S.E.θ x)))
    (good.mono fun p g => (S.E.period p).and (SlidingFunctions.Curves.ae_isConj S.T q g))))).mono fun p ⟨v, f, m, c⟩ => ?_
  exact ⟨_, f.2 _ m (S.E.pos_θ _), c.symm⟩

theorem completes_cls (i : IsInfinite S.E.toCover ι) (good : ∀ᶠ p in cofinite, ∀ u ∈ S.T.inertia p, q u = 1) :
    Completes (q.hom.comp ι) fun p => q (S.T.cls p) := by
  have := S.ground.large
  obtain ⟨Fr, h⟩ := (isConj_frob good).choice
  exact ((i.completes (h.mono fun _ => And.left)).map q.hom q.pos_hom).congr (h.mono fun _ => And.right)

theorem HasClasses.completes (h : S.HasClasses q Λ) (i : IsInfinite S.E.toCover ι) : Completes (q.hom.comp ι) Λ.cls :=
  (completes_cls i (Λ.eventually_good.mono h.good)).congr (Λ.eventually_good.mono h.cls)

theorem HasClasses.isGlobal (h : S.HasClasses q Λ) (i : IsInfinite S.E.toCover ι) (e : ∀ u, Λ.ι u = q (ι (toWeil u))) : Λ.IsGlobal :=
  ⟨_, h.completes i, ContinuousMonoidHom.ext e⟩

end Stage
end FiniteCoverTheory

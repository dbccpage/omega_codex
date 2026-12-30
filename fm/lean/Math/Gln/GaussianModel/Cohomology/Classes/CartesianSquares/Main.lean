import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.PullbackPushforward
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProjectiveSpace

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem push_fst_pull_snd (y : ClassSpace Y R) : push (X.fst Y) (pull (X.snd Y) y) = chi y • 1 := by
  have e := pull_push_fst X.toPoint (pull ((point k).snd Y) y)
  rw [pull_pull, ← chi_smul_one (push ((point k).fst Y) _), chi_push,
    ← push_eq_pull (f := Y.toPoint.pair (.id Y)) (g := (point k).snd Y) (Map.prod_ext ((Map.eq_toPoint _).trans (Map.eq_toPoint _).symm) (by simp)) (by simp)] at e
  simpa using e.symm

theorem push_snd_pull_fst (x : ClassSpace X R) : push (X.snd Y) (pull (X.fst Y) x) = chi x • 1 := by
  have e := congrArg (push (Y.fst X))
    (push_eq_pull (f := (X.snd Y).pair (X.fst Y)) (g := (Y.snd X).pair (Y.fst X)) (by simp) (by simp) (pull (X.fst Y) x))
  have : ((Y.snd X).pair (Y.fst X)).FiniteTor := .of_inverse (e := (X.snd Y).pair (X.fst Y)) (by simp) (by simp)
  rwa [push_push, pull_pull, Map.fst_pair, Map.fst_pair, push_fst_pull_snd] at e

end GaussianCohomology.ClassSpace

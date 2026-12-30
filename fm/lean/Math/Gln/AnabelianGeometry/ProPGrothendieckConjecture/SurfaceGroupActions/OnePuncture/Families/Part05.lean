import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound

namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Filter Matrix
theorem vg0_main : G0 := by
  refine fun p _ X M y c j => ⟨fun ⟨u, f, a, b⟩ => ?_, fun ⟨u, f, a, b⟩ => ?_⟩
  · have : M.C.j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, (M.C.inn e q).1⟩⟩
    have h : ∀ i, ∃ v : X.G, ∀ k : ℕ, IsConj (M.q (X.κ (v.1 ^ k) y)) (M.C.κ ((u i).1 ^ k) (M.q y)) := fun i => by
      obtain ⟨_, ⟨v, m, rfl⟩, _, ⟨d, rfl⟩, e⟩ := Subgroup.mem_sup_of_normal_right.1 (M.cap.2.2.2.1.ge (u i).2)
      refine ⟨⟨v, m⟩, fun k => ?_⟩
      induction k with
      | zero => exact isConj_iff.2 ⟨1, by simp⟩
      | succ k ih =>
        rw [pow_succ', pow_succ', map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, M.cap.2.1]
        nth_rw 1 [← e]
        rw [map_mul, MulAut.mul_apply, (M.C.inn 1 d).2.1]
        exact (M.C.κ (M.ψ v)).toMonoidHom.map_isConj (ih.trans (isConj_iff.2 ⟨d, rfl⟩))
    choose v hv using h
    refine ⟨v, fun k => f k ∘ M.q, fun k => ⟨⟨(a k).1.1.comp M.con.2.1, fun l e _ => funext fun z => (A.iteratedDifference_comp_of_equivariant _ _ M.q.map_mul _ l z).trans
      (congrFun ((a k).1.2 _ (by simpa using e) fun _ _ => trivial) _)⟩, fun y z => by simp [(a k).2 (M.q y)]⟩, ?_⟩
    convert b with i k
    refine congrArg (limUnder atTop) (funext fun m => ?_)
    obtain ⟨d, e⟩ := isConj_iff.1 (hv i (p ^ m))
    rw [← e, (a k).2, inv_mul_cancel_left]
    rfl
  · have s : Continuous M.f.symm := M.con.2.2.2.1.continuous_symm_of_equiv_compact_to_t2 (f := M.f.toEquiv)
    refine ⟨fun i => ⟨_, M.auxiliaryFullCondition.2.2.2.1 ⟨_, (u i).2, rfl⟩⟩, fun k => f k ∘ M.f.symm, fun k => ⟨⟨(a k).1.1.comp s, fun l e _ => funext fun z => (A.iteratedDifference_comp_of_equivariant _ _ M.f.symm.map_mul _ l z).trans
      (congrFun ((a k).1.2 _ (by simpa using e) fun _ _ => trivial) _)⟩, fun y z => by simp [(a k).2 (M.f.symm y)]⟩, ?_⟩
    convert b using 2
    exact Matrix.ext fun i k => congrArg (limUnder atTop) (funext fun m => by simp [← map_pow, ← M.auxiliaryFullCondition.2.1])
theorem onePunctureFamily_G0 : LogarithmConvergenceBounds₂ → G0 := fun _ => vg0_main
end ProPGrothendieck.SurfaceGroupOuterActions.K

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Relator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dualityForm_beta_add_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  unfold PtAtEveryPrime.β form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← map_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem point_beta_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : z.β (0 : M.B) = 0 := by
  have h := dualityForm_beta_add_atEveryPrime z 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem relG_expSeriesUnit_eq_one_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)))
    (hu : ∀ t, u t = expSeriesUnit (z.β (M.ab (s t)))) : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hab : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w := fun v hv w hw =>
    funext fun i => (hP.2.2.1 i).2 v hv w hw
  let f : M.V →* Multiplicative M.B :=
    { toFun := fun v => Multiplicative.ofAdd (M.ab (v : X.F))
      map_one' := by
        have h1 := hab 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at h1
        show Multiplicative.ofAdd (M.ab 1) = Multiplicative.ofAdd 0
        rw [left_eq_add.mp h1]
      map_mul' := fun v w => by
        show Multiplicative.ofAdd (M.ab ((v : X.F) * w)) = Multiplicative.ofAdd (M.ab v + M.ab w)
        rw [hab v v.2 w w.2] }
  let e : Multiplicative M.B →* (PowerSeries z.G.CC)ˣ :=
    { toFun := fun a => expSeriesUnit (z.β (Multiplicative.toAdd a))
      map_one' := by
        show expSeriesUnit (z.β 0) = 1
        rw [point_beta_zero_atEveryPrime, esU_zero]
      map_mul' := fun a b => by
        show expSeriesUnit (z.β (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [dualityForm_beta_add_atEveryPrime, esU_add] }
  let s' : ProPSurfaceGroupDuality.Gen g n → M.V := Sum.elim α (Sum.elim β y)
  have hu' : u = (e.comp f) ∘ s' := by
    funext t
    rw [hu t, hs]
    rcases t with i | i | i <;> rfl
  have hr : ProPSurfaceGroupDuality.surfaceRelator₄ s' = 1 := hM.2.2.1
  rw [hu', map_relG, hr, map_one]

end

end AbsoluteGrothendieck.W71.Du

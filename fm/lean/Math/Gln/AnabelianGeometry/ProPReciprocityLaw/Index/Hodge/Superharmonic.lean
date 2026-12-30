import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Curvature
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Siegel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Metric Hodge

theorem gramSuperharmonic : GramSuperharmonic := by
  intro g J _ _
  let c : ℝ := Fintype.card J * (2 * Fintype.card (Fin (g + g)) * (2 * g)) + 1
  have hc : 0 < c := by positivity
  refine ⟨2 / c, 2 / c * √(Fintype.card ((Fin (g + g) × Fin (g + g)) × J) * c) * (3 * 4),
    by positivity, fun z R Ω r M hR h hol hM => ?_⟩
  have sub {w} (hw : w ∈ ball z (3 * R / 4)) : ball w (R / 4) ⊆ ball z R :=
    ball_subset_ball' (by linarith [mem_ball.1 hw])
  have hodge (w) (hw : w ∈ ball z (3 * R / 4)) := (IsHodgeAt.directSum fun j =>
    (isHodgeAt_hodgeForm (Ω := (Ω · j)) (div_pos hR four_pos) (fun y hy => h y (sub hw hy) j)
      fun a b => (hol j a b).mono (sub hw)).tensorSquare).mono (c' := c) (lt_add_one _).le
  rw [div_div_eq_mul_div] at hodge
  exact IsHodgeAt.isAlmostSuperharmonic (fun w hw => Filter.eventually_of_mem
    (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hw)) hodge) hc (by positivity) hR hM

end MainClauses.AnabelianReciprocity.ProP.Index

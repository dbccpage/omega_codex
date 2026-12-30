import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
open Complex Metric
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics

def dl (h : ℂ) (ψ : ℂ → ℂ) : ℂ → ℂ := fun z => ψ z - ψ (z + h)

lemma differentiable_finiteDifference (h : ℂ) {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ) : Differentiable ℂ (dl h ψ) :=
  hψ.sub (hψ.comp (differentiable_id.add_const h))

lemma norm_dl_le_div_mul (h : ℂ) {R B : ℝ} (hR : 0 < R) {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ) {ρ : ℝ}
    (hB : ∀ z, ‖z‖ ≤ ρ + ‖h‖ + R → ‖ψ z‖ ≤ B) (z : ℂ) (hz : ‖z‖ ≤ ρ) :
    ‖dl h ψ z‖ ≤ ‖h‖ / R * B := by
  have hd : ∀ u ∈ closedBall z ‖h‖, ‖deriv ψ u‖ ≤ B / R := by
    intro u hu
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hR hψ.diffContOnCl fun v hv => hB v ?_
    have h1 : ‖u - z‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using hu
    have h2 : ‖v - u‖ = R := by simpa [dist_eq_norm] using hv
    calc ‖v‖ = ‖(v - u) + (u - z) + z‖ := by congr 1; ring
      _ ≤ ‖v - u‖ + ‖u - z‖ + ‖z‖ := norm_add₃_le
      _ ≤ ρ + ‖h‖ + R := by linarith
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ) (fun u _ => hψ u) hd (convex_closedBall z ‖h‖)
    (mem_closedBall_self (norm_nonneg h)) (show z + h ∈ closedBall z ‖h‖ by simp [dist_eq_norm])
  rw [dl, norm_sub_rev]
  calc ‖ψ (z + h) - ψ z‖ ≤ B / R * ‖z + h - z‖ := this
    _ = ‖h‖ / R * B := by rw [add_sub_cancel_left]; ring

lemma fd_bound (h : ℂ) {R : ℝ} (hR : 0 < R) (N : ℕ) : ∀ (ψ : ℂ → ℂ), Differentiable ℂ ψ → ∀ B : ℝ,
    (∀ z, ‖z‖ ≤ N * (‖h‖ + R) → ‖ψ z‖ ≤ B) → ‖(dl h)^[N] ψ 0‖ ≤ (‖h‖ / R) ^ N * B := by
  induction N with
  | zero => intro ψ _ B hB; simpa using hB 0 (by simp)
  | succ N ih =>
    intro ψ hψ B hB
    rw [Function.iterate_succ_apply]
    have := ih (dl h ψ) (differentiable_finiteDifference h hψ) (‖h‖ / R * B) fun z hz =>
      norm_dl_le_div_mul h hR hψ (ρ := N * (‖h‖ + R)) (fun u hu => hB u (by push_cast; linarith)) z hz
    calc _ ≤ _ := this
      _ = _ := by ring

end ArtinGaloisProofs.ThetaPoissonAsymptotics

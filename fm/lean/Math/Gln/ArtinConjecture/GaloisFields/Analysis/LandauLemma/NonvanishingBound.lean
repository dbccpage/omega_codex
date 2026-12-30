import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
set_option autoImplicit false
open Complex Metric Filter Topology
noncomputable section
namespace ArtinGaloisProofs.landau

theorem logDeriv_bound {g : ℂ → ℂ} {c : ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hg : DifferentiableOn ℂ g (ball c R)) (hne : ∀ z ∈ ball c R, g z ≠ 0)
    (hbd : ∀ z ∈ ball c R, ‖g z‖ ≤ Real.exp A * ‖g c‖) :
    ∀ z ∈ closedBall c (R / 2), ‖deriv g z / g z‖ ≤ 24 * A / R := by
  have hcB : c ∈ ball c R := mem_ball_self hR
  have hd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c R) :=
    (hg.deriv isOpen_ball).div hg hne
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  set L : ℂ → ℂ := fun z => F z - F c with hLdef
  have hL : ∀ z ∈ ball c R, HasDerivAt L (deriv g z / g z) z := by
    intro z hz
    exact (hF z hz).sub_const (F c)
  have hL0 : L c = 0 := by simp [hLdef]
  have hLd : DifferentiableOn ℂ L (ball c R) := fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  set k : ℂ → ℂ := fun z => g z * Complex.exp (-L z) with hkdef
  have hkd : ∀ z ∈ ball c R, HasDerivAt k 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun x => g x * cexp (-L x))
        (deriv g z * cexp (-L z) + g z * (cexp (-L z) * -(deriv g z / g z))) z :=
      hgz.mul ((hL z hz).neg.cexp)
    refine h1.congr_deriv ?_
    have := hne z hz
    have e2 : g z * (deriv g z / g z) = deriv g z := by
      rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ this
    symm
    calc (0:ℂ) = deriv g z * cexp (-L z) - cexp (-L z) * (g z * (deriv g z / g z)) := by
          rw [e2]; ring
      _ = _ := by ring
  have hk : ∀ z ∈ ball c R, k z = g c := by
    intro z hz
    have := IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball c R).isPreconnected
      (fun x hx => (hkd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hkd x hx).deriv) hz hcB
    rw [this]; simp [hkdef, hL0]
  have hre : ∀ z ∈ ball c R, (L z).re ≤ A := by
    intro z hz
    have h1 := congrArg norm (hk z hz)
    simp only [hkdef, norm_mul, Complex.norm_exp, neg_re] at h1
    have hgc : 0 < ‖g c‖ := norm_pos_iff.mpr (hne c hcB)
    have h2 : ‖g z‖ = ‖g c‖ * Real.exp (L z).re := by
      rw [← h1, mul_assoc, ← Real.exp_add]; simp
    have h3 := hbd z hz
    rw [h2, mul_comm] at h3
    have h4 : Real.exp (L z).re ≤ Real.exp A := le_of_mul_le_mul_right h3 hgc
    exact Real.exp_le_exp.mp h4
  have hLbd : ∀ x ∈ closedBall c (3 * R / 4), ‖L x‖ ≤ 6 * A := by
    intro x hx
    set φ : ℂ → ℂ := fun w => L (w + c) with hφ
    have hmem : ∀ w ∈ ball (0 : ℂ) R, w + c ∈ ball c R := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      simpa [mem_ball, dist_eq_norm] using hw
    have hφd : DifferentiableOn ℂ φ (ball 0 R) := by
      intro w hw
      exact ((hL (w + c) (hmem w hw)).differentiableAt.comp w
        (differentiableAt_id.add_const c)).differentiableWithinAt
    have hφm : Set.MapsTo φ (ball 0 R) {z | z.re ≤ A} := fun w hw => hre _ (hmem w hw)
    have hxw : ‖x - c‖ ≤ 3 * R / 4 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hw : x - c ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have hbc := borelCaratheodory_zero hA hφd hφm hR hw (by simp [hφ, hL0])
    simp only [hφ, sub_add_cancel] at hbc
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (x - c)]
  intro z hz
  have hz' : ‖z - c‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hzB : z ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hsub : closedBall z (R / 4) ⊆ ball c R := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x - c‖ = ‖(x - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖x - z‖ + ‖z - c‖ := norm_add_le _ _
      _ < R := by linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := L) (c := z)
    (R := R / 4) (C := 6 * A) (by linarith) (hLd.diffContOnCl_ball hsub) (by
      intro x hx
      apply hLbd
      rw [mem_sphere, dist_eq_norm] at hx
      rw [mem_closedBall, dist_eq_norm]
      calc ‖x - c‖ = ‖(x - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖x - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ 3 * R / 4 := by linarith)
  rw [(hL z hzB).deriv] at hcauchy
  calc ‖deriv g z / g z‖ ≤ 6 * A / (R / 4) := hcauchy
    _ = 24 * A / R := by field_simp; ring

end ArtinGaloisProofs.landau

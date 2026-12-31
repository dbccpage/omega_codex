import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Gln.ArtinConjecture.GaloisFields.Analysis.EntireFunctionBounds.TwoConstants
import Gln.ArtinConjecture.GaloisFields.Analysis.EntireFunctionBounds.LowerBoundOnSegment
set_option autoImplicit false
open MeasureTheory Metric Complex

namespace ArtinGaloisProofs.e_approx

lemma rect_in_ball {a : ℝ} (ha : a ≤ 1 / 8) (u : ℂ) (h1 : -a ≤ u.re) (h2 : u.re ≤ 3)
    (h3 : |u.im| ≤ 2) : u ∈ closedBall (2 : ℂ) 3 := by
  rw [mem_closedBall, dist_eq_norm]
  have hsq : ‖u - 2‖ ^ 2 = (u.re - 2) ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi : u.im ^ 2 ≤ 4 := by nlinarith [abs_nonneg u.im, sq_abs u.im]
  have hr : (u.re - 2) ^ 2 ≤ (17 / 8) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (u - 2)]

lemma K0_nonneg : 0 ≤ K0 := by
  unfold K0
  have h6 := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)
  have hL := Real.log_pos (show (1 : ℝ) < 12 / 11 by norm_num)
  have : 0 ≤ (2 + 19 * Real.log 6) / Real.log (12 / 11) := div_nonneg (by linarith) hL.le
  linarith

end ArtinGaloisProofs.e_approx

set_option maxHeartbeats 800000 in
open ArtinGaloisProofs.e_approx in
theorem ArtinGalois.InducedDatumApproximation.approx_holds : ArtinGalois.InducedDatumApproximation.Approx := by
  unfold ArtinGalois.InducedDatumApproximation.Approx
  intro β C' hβ hβ4 hC'
  set a : ℝ := β / 2 with hadef
  have ha : 0 < a := by rw [hadef]; linarith
  have ha8 : a ≤ 1 / 8 := by rw [hadef]; linarith
  set θ : ℝ := Real.sinh (Real.pi * a / 4) * Real.cos (Real.pi / 4) with hθdef
  set S : ℝ := Real.sinh (Real.pi * (3 + a) / 4) with hSdef
  have hθ : 0 < θ := by
    apply mul_pos
    · rw [Real.sinh_pos_iff]; have := Real.pi_pos; positivity
    · rw [Real.cos_pi_div_four]; positivity
  have hS : 0 < S := by
    rw [hSdef, Real.sinh_pos_iff]; have := Real.pi_pos; positivity
  set c : ℝ := C' + K0 * C' + 2 with hcdef
  refine ⟨2 * S * c / θ, ?_⟩
  intro A hA C hC
  set P₁ : ℝ := C * (1 + Real.exp (6 * C)) with hP₁
  have hP₁pos : 0 < P₁ := by positivity
  set q : ℝ := Real.log P₁ + 2 * K0 * Real.log C + 2 with hqdef
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlP : 0 ≤ Real.log P₁ := by
    apply Real.log_nonneg
    have : 1 ≤ 1 + Real.exp (6 * C) := by linarith [Real.exp_pos (6 * C)]
    nlinarith
  have hq : 0 ≤ q := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) K0_nonneg) hlogC
    linarith
  refine ⟨Real.exp q, ?_⟩
  intro X hX L₁ L₂ h hL₁ hL₂ hh hball hL₂2 hhb hseg
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp hq) hX
  have hX0 : 0 < X := by linarith
  set ℓ : ℝ := Real.log X with hℓdef
  have hℓq : q ≤ ℓ := by rw [hℓdef, ← Real.log_exp q]; exact Real.log_le_log (Real.exp_pos q) hX
  have hℓ0 : 0 ≤ ℓ := le_trans hq hℓq
  have hXC' : X ^ C' = Real.exp (ℓ * C') := Real.rpow_def_of_pos hX0 C'
  have hXA : X ^ (A / 2) = Real.exp (ℓ * (A / 2)) := Real.rpow_def_of_pos hX0 (A / 2)
  have hA0 : 0 ≤ A := by
    refine le_trans ?_ hA
    have : 0 ≤ c := by
      have := mul_nonneg K0_nonneg hC'; rw [hcdef]; linarith
    positivity
  set F : ℂ → ℂ := fun u => L₁ u - Complex.exp (h u) * L₂ u with hFdef
  have hFd : Differentiable ℂ F := hL₁.sub (hh.cexp.mul hL₂)
  set M : ℝ := P₁ * Real.exp (ℓ * C') with hMdef
  set κ : ℝ := A / 2 * ℓ / S with hκdef
  have hκ : 0 ≤ κ := by positivity
  have hbdF : ∀ u : ℂ, -a ≤ u.re → u.re ≤ 3 → |u.im| ≤ 2 → ‖F u‖ ≤ M := by
    intro u h1 h2 h3
    have hu := rect_in_ball ha8 u h1 h2 h3
    obtain ⟨b1, b2⟩ := hball u hu
    have hun : ‖u‖ ≤ 5 := by
      rw [mem_closedBall, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - 2) + 2‖ := by ring_nf
        _ ≤ ‖u - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 5 := by norm_num; linarith
    have he : ‖Complex.exp (h u)‖ ≤ Real.exp (6 * C) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have hb := hhb u (by rw [hadef] at h1; linarith)
      have := Complex.re_le_norm (h u)
      nlinarith
    rw [hXC'] at b1 b2
    calc ‖F u‖ ≤ ‖L₁ u‖ + ‖Complex.exp (h u) * L₂ u‖ := norm_sub_le _ _
      _ ≤ C * Real.exp (ℓ * C') + Real.exp (6 * C) * (C * Real.exp (ℓ * C')) := by
          rw [norm_mul]; gcongr
      _ = M := by rw [hMdef, hP₁]; ring
  have hsmF : ∀ u : ℂ, u.re = 3 → |u.im| ≤ 2 → ‖F u‖ ≤ C / X ^ (A / 2) := by
    intro u h1 h2
    exact hseg u h1 h2
  have hκε : C / X ^ (A / 2) * Real.exp (κ * S) ≤ M := by
    have e : Real.exp (κ * S) = X ^ (A / 2) := by
      rw [hXA, hκdef]; congr 1; field_simp
    rw [e, div_mul_cancel₀ _ (by positivity)]
    rw [hMdef, hP₁]
    have h1 : 1 ≤ Real.exp (ℓ * C') := Real.one_le_exp (mul_nonneg hℓ0 hC')
    have h2 : 1 ≤ 1 + Real.exp (6 * C) := by linarith [Real.exp_pos (6 * C)]
    have : 1 ≤ (1 + Real.exp (6 * C)) * Real.exp (ℓ * C') := by nlinarith
    nlinarith
  have hB : 1 ≤ C * X ^ C' := by
    have : 1 ≤ X ^ C' := Real.one_le_rpow hX1 hC'
    nlinarith
  have hlow := lower hL₂ hB (inv_pos.2 (by linarith : (0:ℝ) < C))
    (fun u hu => (hball u hu).2) hL₂2
  refine le_trans hlow (measure_mono ?_)
  intro t ⟨ht, hne, hge⟩
  refine ⟨ht, hne, ?_⟩
  have hFt := two_const hFd ha hκ hbdF hsmF hκε ht
  rw [← hθdef] at hFt
  have hLB : Real.log (C * X ^ C' / C⁻¹) = 2 * Real.log C + ℓ * C' := by
    rw [div_inv_eq_mul, hXC', show C * Real.exp (ℓ * C') * C = (C * C) * Real.exp (ℓ * C') by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_exp]
    ring
  rw [hLB] at hge
  have hL₂pos : 0 < ‖L₂ (t * I)‖ := norm_pos_iff.2 hne
  have hdiv : L₁ (t * I) / L₂ (t * I) - Complex.exp (h (t * I)) = F (t * I) / L₂ (t * I) := by
    rw [hFdef]; field_simp
  rw [hdiv, norm_div]
  have hc : c ≤ A / 2 * θ / S := by
    rw [le_div_iff₀ hS]
    have := (div_le_iff₀ hθ).1 hA
    linarith
  have hκθ : c * ℓ ≤ κ * θ := by
    have e : κ * θ = ℓ * (A / 2 * θ / S) := by rw [hκdef]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hc hℓ0
    linarith
  have hexp : M * Real.exp (-(κ * θ)) / Real.exp (-(K0 * (2 * Real.log C + ℓ * C') + 2)) ≤ X⁻¹ := by
    rw [hMdef, ← Real.exp_log hP₁pos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub,
      ← Real.exp_log hX0, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    rw [← hℓdef]
    rw [hqdef] at hℓq
    rw [hcdef] at hκθ
    linarith
  calc ‖F (t * I)‖ / ‖L₂ (t * I)‖
      ≤ M * Real.exp (-(κ * θ)) / Real.exp (-(K0 * (2 * Real.log C + ℓ * C') + 2)) :=
        div_le_div₀ (by positivity) hFt (Real.exp_pos _) hge
    _ ≤ X⁻¹ := hexp

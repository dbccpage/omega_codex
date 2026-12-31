import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
open Complex Metric Set Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s3a

theorem exists_log_ball {F : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hF : DifferentiableOn ℂ F (ball c ρ))
    (h0 : ∀ w ∈ ball c ρ, F w ≠ 0) (ℓ₀ : ℂ) (hℓ : exp ℓ₀ = F c) (hρ : 0 < ρ) :
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (ball c ρ) ∧ Λ c = ℓ₀ ∧ ∀ w ∈ ball c ρ, exp (Λ w) = F w := by
  have hop : IsOpen (ball c ρ) := isOpen_ball
  have hd : DifferentiableOn ℂ (deriv F) (ball c ρ) := hF.deriv hop
  have hq : DifferentiableOn ℂ (fun w => deriv F w / F w) (ball c ρ) := hd.div hF h0
  obtain ⟨g, hgc, hg⟩ := (hq.isConservativeOn.isExactOn_ball hq.continuousOn).with_val_at c ℓ₀
  have hgd : DifferentiableOn ℂ g (ball c ρ) := fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  refine ⟨g, hgd, hgc, ?_⟩
  have hφd : DifferentiableOn ℂ (fun w => F w * exp (-g w)) (ball c ρ) := hF.mul hgd.neg.cexp
  have hφ' : (ball c ρ).EqOn (deriv fun w => F w * exp (-g w)) 0 := by
    intro w hw
    have hFw : HasDerivAt F (deriv F w) w := (hF.differentiableAt (hop.mem_nhds hw)).hasDerivAt
    have h1 : HasDerivAt (fun w => F w * exp (-g w))
        (deriv F w * exp (-g w) + F w * (exp (-g w) * -(deriv F w / F w))) w :=
      hFw.mul (hg w hw).neg.cexp
    rw [h1.deriv]
    have hne := h0 w hw
    simp only [Pi.zero_apply]
    field_simp
    ring
  intro w hw
  have hc : c ∈ ball c ρ := mem_ball_self hρ
  have key := hop.is_const_of_deriv_eq_zero (convex_ball c ρ).isPreconnected hφd hφ' hw hc
  simp only [hgc, ← hℓ] at key
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at key
  have he : exp (-g w) * exp (g w) = 1 := by rw [← Complex.exp_add]; simp
  calc exp (g w) = F w * exp (-g w) * exp (g w) := by rw [key, one_mul]
    _ = F w := by rw [mul_assoc, he, mul_one]

theorem log_unique {Λ h : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hΛ : DifferentiableOn ℂ Λ (ball c ρ))
    (hh : DifferentiableOn ℂ h (ball c ρ)) (he : ∀ w ∈ ball c ρ, exp (Λ w) = exp (h w)) (hc : Λ c = h c)
    (hρ : 0 < ρ) : ∀ w ∈ ball c ρ, Λ w = h w := by
  have hop : IsOpen (ball c ρ) := isOpen_ball
  have hdd : DifferentiableOn ℂ (fun w => Λ w - h w) (ball c ρ) := hΛ.sub hh
  have hd' : (ball c ρ).EqOn (deriv fun w => Λ w - h w) 0 := by
    intro w hw
    have hΛw : HasDerivAt Λ (deriv Λ w) w := (hΛ.differentiableAt (hop.mem_nhds hw)).hasDerivAt
    have hhw : HasDerivAt h (deriv h w) w := (hh.differentiableAt (hop.mem_nhds hw)).hasDerivAt
    have hev : (fun v => exp (Λ v)) =ᶠ[𝓝 w] (fun v => exp (h v)) :=
      Filter.eventually_of_mem (hop.mem_nhds hw) (fun v hv => he v hv)
    have d1 := hΛw.cexp
    have d2 := hhw.cexp
    have := d1.unique (d2.congr_of_eventuallyEq hev)
    rw [he w hw] at this
    have hne : exp (h w) ≠ 0 := Complex.exp_ne_zero _
    have hd : deriv Λ w = deriv h w := mul_left_cancel₀ hne this
    have hs : HasDerivAt (fun v => Λ v - h v) (deriv Λ w - deriv h w) w := hΛw.sub hhw
    rw [hs.deriv, hd, sub_self]; rfl
  intro w hw
  have := hop.is_const_of_deriv_eq_zero (convex_ball c ρ).isPreconnected hdd hd' hw (mem_ball_self hρ)
  rw [hc, sub_self] at this
  exact sub_eq_zero.mp this

theorem gauss_bd (p : ℝ) (hp : 0 ≤ p) (x : ℝ) : (1 + |x|) ^ p * Real.exp (-x ^ 2) ≤ Real.exp (p ^ 2 / 4) := by
  have h1 : (1 + |x|) ^ p ≤ Real.exp (p * |x|) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + |x| by positivity)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hp
  calc (1 + |x|) ^ p * Real.exp (-x ^ 2) ≤ Real.exp (p * |x|) * Real.exp (-x ^ 2) := by gcongr
    _ = Real.exp (p * |x| - x ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (p ^ 2 / 4) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (|x| - p / 2), sq_abs x]

theorem rpow_le_mul_add_const (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y → y ^ α ≤ δ * y + C := by
  have ht := tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨(max Y 1) ^ α, Real.rpow_nonneg (by positivity) _, fun y hy => ?_⟩
  rcases le_or_gt y (max Y 1) with h | h
  · have : y ^ α ≤ (max Y 1) ^ α := Real.rpow_le_rpow hy h h0
    nlinarith [mul_nonneg hδ.le hy]
  · have hy1 : 0 < y := lt_of_lt_of_le one_pos (le_of_lt (lt_of_le_of_lt (le_max_right Y 1) h))
    have hyY : Y ≤ y := le_of_lt (lt_of_le_of_lt (le_max_left Y 1) h)
    have hlt := hY y hyY
    have e : y ^ (-(1 - α)) * y = y ^ α := by
      rw [← Real.rpow_add_one hy1.ne']; congr 1; ring
    have hC : 0 ≤ (max Y 1) ^ α := Real.rpow_nonneg (by positivity) _
    rw [← e]
    nlinarith [mul_lt_mul_of_pos_right hlt hy1]

end ArtinGaloisProofs.a12_s3a

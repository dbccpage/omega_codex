import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Cusp
open Metric MeasureTheory Module
open scoped RealInnerProductSpace

theorem norm_le_of_multiplier {f : ℂ → ℂ} {U : Set ℂ} {ζ : ℂ} {K R η : ℝ} (hd : DifferentiableOn ℂ f U)
    (hK : ∀ x ∈ U, ‖f x‖ ≤ K) (hf : ∀ x, f (x + 1) = ζ * f x) (hη : 0 < η) (hζ : η ≤ ‖ζ - 1‖) (hR : 1 < R)
    (A : ℕ) (x : ℂ) (hx : closedBall x (A * R) ⊆ U) : ‖f x‖ ≤ (2 / η / R) ^ A * K := by
  induction A generalizing x with
  | zero => simpa using hK x (by simpa using hx)
  | succ A ih =>
    have h0 := one_pos.trans hR
    have hs (y) (hy : y ∈ ball x R) : closedBall y (A * R) ⊆ U :=
      (closedBall_subset_closedBall' (by push_cast; linarith [mem_ball.1 hy])).trans hx
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (z := x + 1)
      (hd.mono fun y hy => hs y hy (mem_closedBall_self (by positivity)))
      (fun y hy => mem_closedBall_iff_norm.2
        (norm_sub_le_of_le (ih y (hs y hy)) (ih x (hs x (mem_ball_self h0))))) (by simpa)
    rw [hf, dist_eq_norm, ← sub_one_mul, norm_mul, dist_self_add_left, norm_one] at this
    refine le_of_mul_le_mul_left
      (((mul_le_mul_of_nonneg_right hζ (norm_nonneg _)).trans this).trans_eq ?_) hη
    rw [pow_succ]
    field_simp
    ring

variable {E : Type*} [NormedAddCommGroup E] {Λ : Type} {g : Λ → ℂ} {M S η : ℝ}

def gaussianSum (ρ : Λ → E) (g : Λ → ℂ) : ℂ := ∑' w, g w * Real.exp (-‖ρ w‖ ^ 2)

theorem norm_gaussianSum_le {ρ : Λ → E} (hS : HasSum (fun w => Real.exp (-‖ρ w‖ ^ 2 / 2)) S)
    (hg : ∀ w, ‖g w‖ ≤ M) : ‖gaussianSum ρ g‖ ≤ M * S :=
  tsum_of_norm_bounded (hS.mul_left M) fun w => norm_mul_le_of_le (hg w) <| by
    rw [Complex.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    linarith [sq_nonneg ‖ρ w‖]

variable [InnerProductSpace ℝ E]

theorem norm_gaussianSum_le_pow [AddCommGroup Λ] {ρ : Λ →+ E} {v : Λ} {ζ : ℂ}
    (hS : HasSum (fun w => Real.exp (-‖ρ w‖ ^ 2 / 2)) S) (hg : ∀ w, ‖g w‖ ≤ M)
    (hv : ∀ w, g (w + v) = ζ * g w) (hη : 0 < η) (hζ : η ≤ ‖ζ - 1‖) (h0 : 0 < ‖ρ v‖) (h1 : ‖ρ v‖ < 1) (A : ℕ) :
    ‖gaussianSum ρ g‖ ≤ (2 / η) ^ A * Real.exp (3 * (A + 1) ^ 2) * ‖ρ v‖ ^ A * (M * S) := by
  let F (w : Λ) (x : ℂ) := g w * Complex.exp ((-‖ρ w‖ ^ 2 : ℝ) + (2 * x * ⟪ρ w, ρ v⟫ - (x * ‖ρ v‖) ^ 2))
  have hF (w x) (hx : x ∈ ball 0 ((A + 1) / ‖ρ v‖)) :
      ‖F w x‖ ≤ M * (Real.exp (3 * (A + 1) ^ 2) * Real.exp (-‖ρ w‖ ^ 2 / 2)) := by
    refine norm_mul_le_of_le (hg w) ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hx
    have : ‖2 * x * ⟪ρ w, ρ v⟫ - (x * ‖ρ v‖) ^ 2‖ ≤ 2 * ‖x‖ * (‖ρ w‖ * ‖ρ v‖) + (‖x‖ * ‖ρ v‖) ^ 2 :=
      norm_sub_le_of_le (norm_mul_le_of_le (by simp) (by simpa using abs_real_inner_le_norm _ _)) (by simp)
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.add_re, Complex.ofReal_re]
    linarith [(Complex.re_le_norm _).trans this, sq_nonneg (‖ρ w‖ - 2 * (‖x‖ * ‖ρ v‖)),
      pow_le_pow_left₀ (by positivity) hx.le 2]
  have hs := (hS.mul_left (Real.exp (3 * (A + 1) ^ 2))).mul_left M
  convert norm_le_of_multiplier (Complex.differentiableOn_tsum_of_summable_norm hs.summable
    (fun w => by fun_prop) isOpen_ball hF) (fun x hx => tsum_of_norm_bounded hs (hF · x hx)) (fun x => ?_)
    hη hζ ((one_lt_inv₀ h0).2 h1) A 0
    (closedBall_subset_ball (div_lt_div_of_pos_right (lt_add_one _) h0)) using 1
  · simp [gaussianSum, F]
  · rw [div_inv_eq_mul]
    ring
  · rw [← (Equiv.addRight v).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [F, Equiv.coe_addRight, hv, map_add, norm_add_sq_real, inner_add_left,
      real_inner_self_eq_norm_sq]
    push_cast
    ring_nf

variable (E) [FiniteDimensional ℝ E]

theorem exists_sum_exp_le : ∃ C : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ (Λ : Type) (ρ : Λ → E),
    Pairwise (fun v w => r + r ≤ dist (ρ v) (ρ w)) →
      ∀ s : Finset Λ, ∑ w ∈ s, Real.exp (-‖ρ w‖ ^ 2 / 2) ≤ C / r ^ finrank ℝ E := by
  borelize E
  let f (y : E) := Real.exp 1 * Real.exp (-4⁻¹ * ‖y‖ ^ 2)
  have hf : Integrable f := .const_mul (.of_integral_ne_zero <| by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]; positivity) _
  have hV : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_ne_top
  refine ⟨(∫ y, f y) / volume.real (ball (0 : E) 1), fun r ⟨h0, h1⟩ Λ ρ h s => ?_⟩
  rw [div_div, le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := ⋃ w ∈ s, ball (ρ w) r) hf
    (.of_forall fun _ => by dsimp [f]; positivity))
  rw [integral_biUnion_finset s (fun _ _ => measurableSet_ball)
    (fun _ _ _ _ hne => ball_disjoint_ball (h hne)) fun _ _ => hf.integrableOn]
  refine Finset.sum_le_sum fun w _ => le_of_eq_of_le (congrArg _ ?_)
    (setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_ne_top (fun y hy => ?_) hf.integrableOn)
  · simp [measureReal_def, Measure.addHaar_ball_of_pos _ _ h0, h0.le, mul_comm]
  · simp only [f, ← Real.exp_add, Real.exp_le_exp]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_lt_of_mem_ball (ball_subset_ball h1 hy)).le 2,
      sq_nonneg (‖ρ w‖ - 1)]

theorem exists_prod_gaussianSum_le (J : Type) [Fintype J] (hη : 0 < η) : ∃ C ≥ 0,
    ∀ (Λ : Type) [AddCommGroup Λ] (ρ : Λ →+ E) (v : Λ), 0 < ‖ρ v‖ → (∀ w ≠ 0, ‖ρ v‖ ≤ 2 * ‖ρ w‖) →
      ∀ (M : ℝ) (g : J → Λ → ℂ) (i : J) (ζ : ℂ), (∀ j w, ‖g j w‖ ≤ M) → η ≤ ‖ζ - 1‖ →
        (∀ w, g i (w + v) = ζ * g i w) → ∏ j, ‖gaussianSum ρ (g j)‖ ≤ C * M ^ Fintype.card J := by
  classical
  obtain ⟨C, hC⟩ := exists_sum_exp_le E
  let A := finrank ℝ E * Fintype.card J
  let K := max 1 ((2 / η) ^ A * Real.exp (3 * (A + 1) ^ 2))
  refine ⟨K * (|C| * 4 ^ finrank ℝ E) ^ Fintype.card J, by positivity,
    fun Λ _ ρ v h0 hv M g i ζ hg hζ hi => ?_⟩
  have hM := (norm_nonneg _).trans (hg i 0)
  set ℓ := min ‖ρ v‖ 1 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hs := hC (ℓ / 4) ⟨by positivity, by linarith [min_le_right ‖ρ v‖ 1]⟩ Λ ρ fun a b h => by
    dsimp only
    rw [dist_eq_norm, ← map_sub]
    linarith [min_le_left ‖ρ v‖ 1, hv _ (sub_ne_zero.2 h)]
  obtain ⟨S, hS⟩ := summable_of_sum_le (fun _ => Real.exp_nonneg _) hs
  have hS0 := hS.nonneg fun _ => Real.exp_nonneg _
  have key : ‖gaussianSum ρ (g i)‖ ≤ K * ℓ ^ A * (M * S) := by
    obtain h | h := lt_or_ge ‖ρ v‖ 1
    · grw [hℓ, min_eq_left h.le, norm_gaussianSum_le_pow hS (hg i) hi hη hζ h0 h A]
      gcongr
      exact le_max_right ..
    · grw [hℓ, min_eq_right h, one_pow, mul_one, norm_gaussianSum_le hS (hg i)]
      exact le_mul_of_one_le_left (by positivity) (le_max_left ..)
  calc _ ≤ ∏ j, (if j = i then K * ℓ ^ A else 1) * (M * S) := by
        gcongr with j
        split_ifs with h
        exacts [h ▸ key, (one_mul (M * S)).symm ▸ norm_gaussianSum_le hS (hg j)]
    _ = K * ℓ ^ A * (M * S) ^ Fintype.card J := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ K * ℓ ^ A * (M * (|C| / (ℓ / 4) ^ finrank ℝ E)) ^ Fintype.card J := by
        gcongr
        grw [hasSum_le_of_sum_le hS hs, ← le_abs_self]
    _ = _ := by
        simp only [A, mul_pow, div_pow, pow_mul]
        field_simp

end MainClauses.AnabelianReciprocity.Forms.Theta.Cusp

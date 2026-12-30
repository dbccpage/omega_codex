import Gln.ForMathlib.NumberTheory.Perron.Shift
import Gln.ForMathlib.NumberTheory.Perron.Unsmooth

open Complex Finset

namespace Science.Perron

variable {ι : Type*} {S : Finset ι} {r ρ : ι → ℂ} {b : ℕ → ℂ} {G : ℂ → ℂ} {D B η T : ℝ}

lemma norm_rieszError_le_of_line {σ M x : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) (hs : LSeriesSummable b σ)
    (hM : ∑' n, ‖LSeries.term b σ n‖ + (∑ j ∈ S, ‖r j‖) / (σ - 1) ≤ M)
    (hρ : ∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (hT : 1 ≤ T)
    (hG : DifferentiableOn ℂ G (Set.Icc (1 - η) 2 ×ℂ Set.Icc (-T) T))
    (hB : ∀ s ∈ Set.Icc (1 - η) 2 ×ℂ Set.Icc (-T) T, ‖G s‖ ≤ B)
    (hGb : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ T → G s = LSeries b s - ∑ j ∈ S, r j / (s - ρ j))
    (hx : 1 ≤ x) (hxσ : x ^ σ = 2 * x) :
    ‖rieszError S r ρ b x‖ ≤ 16 * B * (x ^ 2 * x ^ (-η)) + (16 * B + 8 * M) * 2 * (x ^ 2 * (1 / T)) := by
  have hx0 : 0 < x := by linarith
  have hsub : Set.Icc (1 - η) σ ×ℂ Set.Icc (-T) T ⊆ Set.Icc (1 - η) 2 ×ℂ Set.Icc (-T) T :=
    fun s hs => ⟨⟨hs.1.1, hs.1.2.trans h2⟩, hs.2⟩
  have key := norm_integral_le_of_rect (a := 1 - η) (σ := σ) (x := x) (M := M)
    (by linarith) (by linarith) h2 hT hx (hG.mono hsub) (fun s hs => hB s (hsub hs))
    (continuous_sub_poles (r := r) h1 hs fun j hj => (hρ j hj).2)
    (fun t => (norm_sub_poles_le h1 hs (fun j hj => (hρ j hj).2) t).trans hM)
    (fun t ht => hGb _ (by simpa using h1) (by simpa using h2) (by simpa using abs_le.2 ht))
  rw [integral_sub_poles h1 hs (fun j hj => ⟨by linarith [(hρ j hj).1], (hρ j hj).2⟩) hx, norm_mul, hxσ] at key
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have e : rieszError S r ρ b x = x * (∑ n ∈ Icc 1 ⌊x⌋₊, b n * (1 - n / x) -
        ∑ j ∈ S, r j * ((x : ℂ) ^ ρ j / (ρ j * (ρ j + 1)) - 1 / ρ j + 1 / ((ρ j + 1) * x))) := by
    rw [rieszError, mul_sub, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun n _ => by field_simp
    · refine sum_congr rfl fun j hj => ?_
      rw [cpow_add _ _ hxc, cpow_one, ← div_div 1 (ρ j + 1)]
      generalize 1 / (ρ j + 1) = w
      field_simp
  have hπ : 1 ≤ ‖(2 * Real.pi : ℂ)‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp only [norm_ofNat]; linarith [Real.pi_gt_three]
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg hx0.le]
  have key2 := (le_mul_of_one_le_left (norm_nonneg _) hπ).trans key
  refine (mul_le_mul_of_nonneg_left key2 hx0.le).trans ?_
  rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
  exact le_of_eq (by ring)

private lemma norm_rieszError_le (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n))
    (hρ : ∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (hT : 1 ≤ T)
    (hG : DifferentiableOn ℂ G (Set.Icc (1 - η) 2 ×ℂ Set.Icc (-T) T))
    (hB : ∀ s ∈ Set.Icc (1 - η) 2 ×ℂ Set.Icc (-T) T, ‖G s‖ ≤ B)
    (hGb : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ T → G s = LSeries b s - ∑ j ∈ S, r j / (s - ρ j))
    {x : ℝ} (hx : 2 ≤ x) :
    ‖rieszError S r ρ b x‖ ≤
      432 * (D + B + ∑ j ∈ S, ‖r j‖) * x ^ 2 * Real.log x ^ 2 * (x ^ (-η) + 1 / T) := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hb 1 le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (by simp [mem_reProdIm, hη]; linarith))
  have hx0 : 0 < x := by linarith
  have l2 := Real.log_two_gt_d9
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  set L := Real.log x with hLdef
  set R := ∑ j ∈ S, ‖r j‖ with hR
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  set σ := 1 + Real.log 2 / L with hσ
  have hq : 0 < Real.log 2 / L := div_pos (by linarith) (by linarith)
  have hq1 : Real.log 2 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h1 : 1 < σ := by linarith
  have h2 : σ ≤ 2 := by linarith
  have hxσ : x ^ σ = 2 * x := by
    rw [hσ, Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0, ← hLdef,
      mul_div_cancel₀ _ (by linarith), Real.exp_log two_pos, mul_comm]
  obtain ⟨hs, ht⟩ := tsum_norm_term_le hb h1 h2
  have hi : 1 / (σ - 1) ^ 2 ≤ 3 * L ^ 2 := by
    rw [hσ, add_sub_cancel_left, div_pow, one_div_div, div_le_iff₀ (by positivity)]
    have : 1 ≤ 3 * Real.log 2 ^ 2 := by nlinarith
    nlinarith [sq_nonneg L]
  have hi1 : 1 / (σ - 1) ≤ 1 / (σ - 1) ^ 2 :=
    one_div_le_one_div_of_le (by have := sub_pos.2 h1; positivity) (by nlinarith)
  have hi0 : 1 ≤ 3 * L ^ 2 := by nlinarith
  refine (norm_rieszError_le_of_line (M := (9 * D + R) * (3 * L ^ 2)) h1 h2 hs (by
      rw [add_mul, ← hR, ← mul_one_div R]
      refine add_le_add (ht.trans ?_) ?_
      · rw [← mul_one_div]; gcongr
      · gcongr; exact hi1.trans hi) hρ hη hη' hT hG hB hGb (by linarith) hxσ).trans ?_
  have hp : 0 ≤ x ^ (-η) := by positivity
  have a1 : 16 * B ≤ 432 * (D + B + R) * L ^ 2 := by nlinarith [sq_nonneg L]
  have a2 : (16 * B + 8 * ((9 * D + R) * (3 * L ^ 2))) * 2 ≤ 432 * (D + B + R) * L ^ 2 := by nlinarith [sq_nonneg L]
  calc _ ≤ 432 * (D + B + R) * L ^ 2 * (x ^ 2 * x ^ (-η)) + 432 * (D + B + R) * L ^ 2 * (x ^ 2 * (1 / T)) := by
        have : 0 < T := by linarith
        gcongr
    _ = _ := by ring

theorem norm_sum_sub_le_of_rect (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n))
    (hρ : ∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1 / 2) (hT : 1 ≤ T)
    (hG : DifferentiableOn ℂ G (Set.Icc (1 - η) 2 ×ℂ Set.Icc (-T) T))
    (hB : ∀ s ∈ Set.Icc (1 - η) 2 ×ℂ Set.Icc (-T) T, ‖G s‖ ≤ B)
    (hGb : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ T → G s = LSeries b s - ∑ j ∈ S, r j / (s - ρ j))
    {x : ℝ} (hx : 2 ≤ x) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, b n - ∑ j ∈ S, r j * (x : ℂ) ^ ρ j / ρ j‖ ≤
      10 ^ 5 * (D + B + ∑ j ∈ S, ‖r j‖) * x * Real.log x ^ 2 * (x ^ (-η / 2) + 1 / √T) := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hb 1 le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (by simp [mem_reProdIm, hη]; linarith))
  have hx0 : 0 < x := by linarith
  have l2 := Real.log_two_gt_d9
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  set δ := x ^ (-η / 2) + 1 / √T with hδ
  have hT1 : 1 ≤ √T := Real.one_le_sqrt.2 hT
  have p1 : 0 < x ^ (-η / 2) := by positivity
  have p2 : 0 < 1 / √T := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ≤ 2 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos (x := x) (z := -η / 2) (by linarith) (by linarith)
    have := (div_le_one (by linarith)).2 hT1
    linarith
  have hsq : x ^ (-η) + 1 / T ≤ δ ^ 2 := by
    have e1 : x ^ (-η) = (x ^ (-η / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    have e2 : 1 / T = (1 / √T) ^ 2 := by rw [div_pow, Real.sq_sqrt (by linarith), one_pow]
    rw [e1, e2, hδ]; nlinarith
  have hh : 1 ≤ x * δ := by
    have : x ^ (-1 : ℝ) ≤ x ^ (-η / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at this
    calc 1 = x * x⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
      _ ≤ _ := by gcongr; linarith
  have h3 : x + x * δ ≤ 3 * x := by nlinarith
  have hlog : Real.log (x + x * δ) ≤ 3 * Real.log x := by
    have : Real.log (x ^ 3) = 3 * Real.log x := by simp
    rw [← this]
    exact Real.log_le_log (by positivity) (by nlinarith [mul_pos hx0 hx0])
  have hlog0 : 0 ≤ Real.log (x + x * δ) := Real.log_nonneg (by linarith)
  set L := Real.log x with hLdef
  set R := ∑ j ∈ S, ‖r j‖ with hR
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  have hW : 0 ≤ D + B + R := by positivity
  have hT0 : 0 < T := by linarith
  have key := norm_le_of_rieszError (r := r) (x := x) (h := x * δ)
    (E := 432 * (D + B + R) * (3 * x) ^ 2 * (3 * L) ^ 2 * δ ^ 2) hb hρ (by linarith) (by linarith)
    ((norm_rieszError_le hb hρ hη hη' hT hG hB hGb hx).trans (by
      rw [← hR, ← hLdef]
      gcongr <;> linarith))
    ((norm_rieszError_le hb hρ hη hη' hT hG hB hGb (x := x + x * δ) (by linarith)).trans (by
      rw [← hR]
      gcongr
      refine le_trans (add_le_add ?_ le_rfl) hsq
      exact Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)))
  refine key.trans ?_
  rw [← hR]
  clear key hsq
  clear_value δ L R
  have hi0 : 1 ≤ 3 * L ^ 2 := by nlinarith
  have hi1 : 1 + 3 * L ≤ 8 * L ^ 2 := by nlinarith
  have a1 : (x * δ + 1) * (D * (1 + Real.log (x + x * δ))) ≤ 2 * (x * δ) * ((D + B + R) * (8 * L ^ 2)) := by
    gcongr <;> linarith
  have a2 : R * (x * δ + 2) ≤ (D + B + R) * (3 * (x * δ) * (3 * L ^ 2)) := by
    gcongr
    · linarith
    · nlinarith
  have a3 : 2 * (432 * (D + B + R) * (3 * x) ^ 2 * (3 * L) ^ 2 * δ ^ 2) / (x * δ) =
      69984 * ((D + B + R) * x * L ^ 2 * δ) := by field_simp; ring
  have a4 : 0 ≤ (D + B + R) * x * L ^ 2 * δ := by positivity
  rw [a3]
  linarith

end Science.Perron

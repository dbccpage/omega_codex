import Gln.ForMathlib.NumberTheory.Perron.Proof.Defs

open Complex Finset

namespace Science.Perron

lemma tsum_norm_term_le {b : ℕ → ℂ} {D σ : ℝ} (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n)) (h1 : 1 < σ)
    (h2 : σ ≤ 2) : LSeriesSummable b σ ∧ ∑' n, ‖LSeries.term b σ n‖ ≤ 9 * D / (σ - 1) ^ 2 := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hb 1 le_rfl)
  set ε := (σ - 1) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hσ : σ - 1 = 2 * ε := by linarith
  have key : ∀ n : ℕ, ‖LSeries.term b σ (n + 1)‖ ≤ D * (1 + 1 / ε) * (1 / (n + 1 : ℝ) ^ (1 + ε)) := by
    intro n
    have hn : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    rw [LSeries.norm_term_eq, ite_eq_right (by omega), ofReal_re]
    have h3 := hb (n + 1) (by omega)
    push_cast at h3 ⊢
    have h4 := Real.log_le_rpow_div (x := n + 1) (by linarith) hε0
    have h5 : 1 ≤ (n + 1 : ℝ) ^ ε := Real.one_le_rpow hn hε0.le
    have h6 : (n + 1 : ℝ) ^ σ = (n + 1 : ℝ) ^ ε * (n + 1 : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; linarith
    rw [h6, ← div_div, mul_one_div]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    refine h3.trans ?_
    rw [mul_assoc]
    gcongr
    calc _ ≤ (n + 1 : ℝ) ^ ε + (n + 1 : ℝ) ^ ε / ε := by gcongr
      _ = _ := by ring
  have hs : Summable fun n : ℕ => 1 / (n + 1 : ℝ) ^ (1 + ε) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by linarith : 1 < 1 + ε))
    simpa using this
  have hs' : Summable fun n : ℕ => ‖LSeries.term b σ (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) key (hs.mul_left _)
  have hs'' : Summable fun n : ℕ => ‖LSeries.term b σ n‖ := (summable_nat_add_iff 1).1 hs'
  refine ⟨hs''.of_norm, ?_⟩
  rw [hs''.tsum_eq_zero_add, LSeries.term_zero, norm_zero, zero_add]
  refine (hs'.tsum_le_tsum key (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h7 := ZetaAsymptotics.zeta_limit_aux1 (by linarith : 1 < 1 + ε)
  have h8 : 0 ≤ (1 + ε) * ZetaAsymptotics.termTSum (1 + ε) :=
    mul_nonneg (by linarith) (tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _)
  rw [add_sub_cancel_left] at h7
  have h9 : 1 + 1 / ε ≤ 3 / (2 * ε) := by
    rw [le_div_iff₀ (by linarith)]; field_simp; linarith
  calc _ ≤ D * (3 / (2 * ε)) * (3 / (2 * ε)) := by gcongr; linarith
    _ = _ := by rw [hσ]; field_simp; ring

private lemma norm_cpow_second_diff_le {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re ≤ 1) {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) :
    ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) - (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) - h * ((x : ℂ) ^ ρ / ρ)‖ ≤
      h * h := by
  have hρ : ρ ≠ 0 := by rintro rfl; simp at h0
  have hρ' : ρ ≠ -1 := by rintro rfl; simp at h0; linarith
  have a1 : ∀ u ∈ Set.Icc x (x + h), ‖(u : ℂ) ^ ρ / ρ - (x : ℂ) ^ ρ / ρ‖ ≤ 1 * (u - x) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u : ℝ => (u : ℂ) ^ ρ / ρ)
      (f' := fun u : ℝ => (u : ℂ) ^ (ρ - 1)) (fun u hu => by
        have := hasDerivAt_ofReal_cpow_const' (x := u) (by linarith [hu.1]) (r := ρ - 1)
          (fun h => hρ (by linear_combination h))
        simp only [sub_add_cancel] at this
        exact this.hasDerivWithinAt) fun u hu => by
        rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (by simp; linarith)
  have a2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := x + h) (C := h)
    (f := fun u : ℝ => (u : ℂ) ^ (ρ + 1) / (ρ + 1) / ρ - u * ((x : ℂ) ^ ρ / ρ))
    (f' := fun u : ℝ => (u : ℂ) ^ ρ / ρ - (x : ℂ) ^ ρ / ρ) (fun u hu => by
      have h2 := (hasDerivAt_ofReal_cpow_const' (x := u) (by linarith [hu.1]) hρ').div_const ρ
      have h3 := ((hasDerivAt_id (u : ℂ)).comp_ofReal).mul_const ((x : ℂ) ^ ρ / ρ)
      simp only [one_mul, id] at h3
      exact (h2.sub h3).hasDerivWithinAt) (fun u hu => by
      linarith [a1 u ⟨hu.1, hu.2.le⟩, hu.2]) (x + h) ⟨by linarith, le_rfl⟩
  rw [add_sub_cancel_left] at a2
  refine le_trans (le_of_eq ?_) a2
  congr 1
  rw [div_div, div_div, mul_comm (ρ + 1)]
  simp only [ofReal_add]; ring

private lemma norm_riesz_diff_le {b : ℕ → ℂ} {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) :
    ‖∑ n ∈ Icc 1 ⌊x + h⌋₊, b n * ((x + h : ℝ) - n) - ∑ n ∈ Icc 1 ⌊x⌋₊, b n * (x - n) - h * ∑ n ∈ Icc 1 ⌊x⌋₊, b n‖ ≤
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖b n‖) * h := by
  have hle : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have e : ∀ N : ℕ, Icc 1 N = Ioc 0 N := fun N => rfl
  have e2 : ∑ n ∈ Icc 1 ⌊x + h⌋₊, b n * ((x + h : ℝ) - n) - ∑ n ∈ Icc 1 ⌊x⌋₊, b n * (x - n) -
      h * ∑ n ∈ Icc 1 ⌊x⌋₊, b n = ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, b n * ((x + h : ℝ) - n) := by
    rw [e, e, ← sum_Ioc_consecutive _ (Nat.zero_le _) hle, mul_sum, add_sub_right_comm, add_sub_right_comm,
      ← sum_sub_distrib, ← sum_sub_distrib, sum_eq_zero, zero_add]
    intro n _; push_cast; ring
  rw [e2, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [mem_Ioc, Nat.le_floor_iff (by linarith), Nat.floor_lt (by linarith)] at hn
  rw [norm_mul, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  gcongr
  linarith

lemma norm_le_of_rieszError_of_short {ι : Type*} {S : Finset ι} {r ρ : ι → ℂ} {b : ℕ → ℂ} {x h E : ℝ}
    (hρ : ∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1)
    (hx : 1 ≤ x) (hh : 0 < h) (h1 : ‖rieszError S r ρ b x‖ ≤ E) (h2 : ‖rieszError S r ρ b (x + h)‖ ≤ E) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, b n - ∑ j ∈ S, r j * (x : ℂ) ^ ρ j / ρ j‖ ≤
      2 * E / h + ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖b n‖ + (∑ j ∈ S, ‖r j‖) * (h + 2) := by
  have a := norm_riesz_diff_le (b := b) hx hh.le
  have c : ‖∑ j ∈ S, r j * (((x + h : ℝ) : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) -
      (x : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) - h * ((x : ℂ) ^ ρ j / ρ j) - h / ρ j)‖ ≤
      (∑ j ∈ S, ‖r j‖) * (h * h + 2 * h) := by
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add
      (norm_cpow_second_diff_le (by linarith [(hρ j hj).1]) (hρ j hj).2 hx hh.le) ?_)
    have : 1 / 2 ≤ ‖ρ j‖ := (hρ j hj).1.trans (re_le_norm _)
    rw [norm_div, norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ (by linarith)]
    nlinarith
  have e : (h : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, b n - ∑ j ∈ S, r j * (x : ℂ) ^ ρ j / ρ j) =
      rieszError S r ρ b (x + h) - rieszError S r ρ b x -
      (∑ n ∈ Icc 1 ⌊x + h⌋₊, b n * ((x + h : ℝ) - n) - ∑ n ∈ Icc 1 ⌊x⌋₊, b n * (x - n) -
        h * ∑ n ∈ Icc 1 ⌊x⌋₊, b n) +
      ∑ j ∈ S, r j * (((x + h : ℝ) : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) -
        (x : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) - h * ((x : ℂ) ^ ρ j / ρ j) - h / ρ j) := by
    have : ∑ j ∈ S, r j * (((x + h : ℝ) : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) -
        (x : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) - h * ((x : ℂ) ^ ρ j / ρ j) - h / ρ j) =
        ∑ j ∈ S, r j * (((x + h : ℝ) : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) - (x + h : ℝ) / ρ j + 1 / (ρ j + 1)) -
        ∑ j ∈ S, r j * ((x : ℂ) ^ (ρ j + 1) / (ρ j * (ρ j + 1)) - x / ρ j + 1 / (ρ j + 1)) -
        h * ∑ j ∈ S, r j * (x : ℂ) ^ ρ j / ρ j := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      generalize ((x + h : ℝ) : ℂ) ^ (ρ j + 1) = w
      push_cast; ring
    rw [this, rieszError, rieszError]; ring
  have f := congrArg norm e
  rw [norm_mul, norm_real, Real.norm_of_nonneg hh.le] at f
  have g : h * ‖∑ n ∈ Icc 1 ⌊x⌋₊, b n - ∑ j ∈ S, r j * (x : ℂ) ^ ρ j / ρ j‖ ≤
      E + E + (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖b n‖) * h + (∑ j ∈ S, ‖r j‖) * (h * h + 2 * h) := by
    rw [f]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h2 h1)) a)) c)
  refine le_of_mul_le_mul_left (g.trans (le_of_eq ?_)) hh
  field_simp; ring

lemma norm_le_of_rieszError {ι : Type*} {S : Finset ι} {r ρ : ι → ℂ} {b : ℕ → ℂ} {D x h E : ℝ}
    (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n)) (hρ : ∀ j ∈ S, 1 / 2 ≤ (ρ j).re ∧ (ρ j).re ≤ 1)
    (hx : 1 ≤ x) (hh : 0 < h) (h1 : ‖rieszError S r ρ b x‖ ≤ E) (h2 : ‖rieszError S r ρ b (x + h)‖ ≤ E) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, b n - ∑ j ∈ S, r j * (x : ℂ) ^ ρ j / ρ j‖ ≤
      2 * E / h + (h + 1) * (D * (1 + Real.log (x + h))) + (∑ j ∈ S, ‖r j‖) * (h + 2) := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hb 1 le_rfl)
  have hle : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hl : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  refine (norm_le_of_rieszError_of_short hρ hx hh h1 h2).trans (add_le_add (add_le_add le_rfl
    ((sum_le_card_nsmul _ _ (D * (1 + Real.log (x + h))) fun n hn => ?_).trans ?_)) le_rfl)
  · rw [mem_Ioc, Nat.le_floor_iff (by linarith), Nat.floor_lt (by linarith)] at hn
    have hn1 : (1 : ℝ) ≤ n := by linarith
    refine (hb n (by exact_mod_cast hn1)).trans ?_
    gcongr; exact hn.2
  · rw [nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hle]
    gcongr
    linarith [Nat.floor_le (a := x + h) (by linarith), Nat.lt_floor_add_one x]

end Science.Perron

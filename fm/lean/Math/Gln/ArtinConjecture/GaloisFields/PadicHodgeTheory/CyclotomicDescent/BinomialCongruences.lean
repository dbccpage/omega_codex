import Gln.ArtinConjecture.GaloisFields.LocalFields.PadicAnalysis.LogarithmInjective
import Mathlib
set_option autoImplicit false
open Filter Topology
open scoped Nat

namespace ArtinGaloisProofs.theta178
variable {p : ℕ} [hp : Fact p.Prime]

lemma inv_norm_le (j : ℕ) (hj : j ≠ 0) : ‖(j : ℚ_[p])‖⁻¹ ≤ j := by
  obtain ⟨v, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj p hp.out.one_lt.ne'
  have hr1 : ‖(r : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hr)).symm
  have h : (p : ℝ) ^ v ≤ j := by
    have : p ^ v ≤ j := e ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hr))
    exact_mod_cast this
  have e' : ‖(j : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ v := by
    rw [e]; push_cast; rw [norm_mul, norm_pow, Padic.norm_p, hr1, mul_one]
  rw [e', inv_pow, inv_inv]; exact h

lemma nat_bd (i : ℕ) : i + 2 ≤ p * (p ^ 2) ^ i := by
  have h2 : 2 ≤ p := hp.out.two_le
  induction i with
  | zero => simpa using h2
  | succ i ih =>
    have h4 : 4 ≤ p ^ 2 := by nlinarith
    rw [pow_succ, ← mul_assoc]
    nlinarith

lemma term_bd {w : ℚ_[p]} (hw : ‖w‖ ≤ ((p : ℝ)⁻¹) ^ 2) (i : ℕ) :
    ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹ ≤ p * ‖w‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have a := inv_norm_le (p := p) (i + 2) (by omega)
  have b : ((i + 2 : ℕ) : ℝ) ≤ (p : ℝ) * ((p : ℝ) ^ 2) ^ i := by exact_mod_cast nat_bd (p := p) i
  have c : ‖w‖ ^ i * ((p : ℝ) ^ 2) ^ i ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ (by positivity)
    calc ‖w‖ * (p : ℝ) ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 * (p : ℝ) ^ 2 := by gcongr
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]
  calc ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹ ≤ ‖w‖ ^ (i + 2) * (p * ((p : ℝ) ^ 2) ^ i) := by
        gcongr; exact a.trans b
    _ = p * ‖w‖ ^ 2 * (‖w‖ ^ i * ((p : ℝ) ^ 2) ^ i) := by ring
    _ ≤ p * ‖w‖ ^ 2 * 1 := by gcongr
    _ = p * ‖w‖ ^ 2 := mul_one _

lemma binom_bd {w : ℚ_[p]} (hw : ‖w‖ ≤ ((p : ℝ)⁻¹) ^ 2) (n : ℕ) (hn : 0 < n) :
    ‖((1 + w) ^ n - 1) / n - w‖ ≤ p * ‖w‖ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set T : ℚ_[p] := ∑ i ∈ Finset.range k, w ^ (i + 2) * ((k + 1).choose (i + 2) : ℚ_[p]) with hT
  have e1 : (1 + w) ^ (k + 1) = T + w * (k + 1 : ℕ) + 1 := by
    rw [add_comm, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_one_right, zero_add,
      pow_one, Nat.cast_one, hT]
  have hk : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e2 : ((1 + w) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℚ_[p]) - w = T / ((k + 1 : ℕ) : ℚ_[p]) := by
    rw [e1]; field_simp; ring
  have hn' : 0 < ‖((k + 1 : ℕ) : ℚ_[p])‖ := norm_pos_iff.2 hk
  have bT : ‖T‖ ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖ * (p * ‖w‖ ^ 2) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    have e3 : w ^ (i + 2) * ((k + 1).choose (i + 2) : ℚ_[p]) =
        ((k + 1 : ℕ) : ℚ_[p]) * (k.choose (i + 1) : ℚ_[p]) * w ^ (i + 2) / ((i + 2 : ℕ) : ℚ_[p]) := by
      have hi : ((i + 2 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have c : ((k + 1 : ℕ) : ℚ_[p]) * (k.choose (i + 1) : ℚ_[p]) =
          ((k + 1).choose (i + 2) : ℚ_[p]) * ((i + 2 : ℕ) : ℚ_[p]) := by
        exact_mod_cast Nat.add_one_mul_choose_eq k (i + 1)
      rw [c]; field_simp
    rw [e3, norm_div, norm_mul, norm_mul, norm_pow, div_eq_mul_inv]
    have c1 : ‖(k.choose (i + 1) : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    calc ‖((k + 1 : ℕ) : ℚ_[p])‖ * ‖(k.choose (i + 1) : ℚ_[p])‖ * ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹
        ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖ * 1 * ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹ := by gcongr
      _ = ‖((k + 1 : ℕ) : ℚ_[p])‖ * (‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹) := by ring
      _ ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖ * (p * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (term_bd hw i) (norm_nonneg _)
  rw [e2, norm_div, div_le_iff₀ hn', mul_comm]; exact bT

lemma norm_padicLog₄ {x : ℚ_[p]} (hx : ‖x - 1‖ ≤ ((p : ℝ)⁻¹) ^ 2) : ‖ArtinSoluble.P.padicLogarithm x‖ = ‖x - 1‖ := by
  obtain ⟨u, hu⟩ : ∃ u, u = x - 1 := ⟨_, rfl⟩
  rw [← hu] at hx ⊢
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have x1 : x = 1 + u := by rw [hu]; ring
  have pu : (p : ℝ) * ‖u‖ ≤ (p : ℝ)⁻¹ := by
    calc (p : ℝ) * ‖u‖ ≤ p * ((p : ℝ)⁻¹) ^ 2 := by gcongr
      _ = (p : ℝ)⁻¹ := by field_simp
  have q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have c2 : (p : ℝ) * ‖u‖ ^ 2 ≤ (p : ℝ)⁻¹ * ‖u‖ := by
    rw [pow_two, ← mul_assoc]; gcongr
  set a : ℕ → ℚ_[p] := fun n => (x ^ (n !) - 1) / ((n ! : ℕ) : ℚ_[p]) with ha
  have f1 : ∀ n, ‖a n - u‖ ≤ p * ‖u‖ ^ 2 := fun n => by
    have := binom_bd hx (n !) (Nat.factorial_pos n); rw [← x1] at this; exact this
  have f2 : ∀ n, ‖x ^ (n !) - 1‖ ≤ ‖((n ! : ℕ) : ℚ_[p])‖ * ‖u‖ := fun n => by
    have han : ‖a n‖ ≤ ‖u‖ := by
      rw [show a n = (a n - u) + u by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((f1 n).trans (c2.trans (mul_le_of_le_one_left (norm_nonneg _) q1.le))) le_rfl)
    have hn : ((n ! : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have : x ^ (n !) - 1 = ((n ! : ℕ) : ℚ_[p]) * a n := by simp only [ha]; field_simp
    rw [this, norm_mul]; gcongr
  have f3 : ∀ n, ‖a (n + 1) - a n‖ ≤ p * ‖u‖ ^ 2 * ‖((n ! : ℕ) : ℚ_[p])‖ := fun n => by
    obtain ⟨w, hw⟩ : ∃ w, w = x ^ (n !) - 1 := ⟨_, rfl⟩
    have hN : ((n ! : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have wle : ‖w‖ ≤ ‖((n ! : ℕ) : ℚ_[p])‖ * ‖u‖ := hw ▸ f2 n
    have N1 : ‖((n ! : ℕ) : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    have wp : ‖w‖ ≤ ((p : ℝ)⁻¹) ^ 2 := wle.trans ((mul_le_of_le_one_left (norm_nonneg _) N1).trans hx)
    have hx' : x ^ ((n + 1)!) = (1 + w) ^ (n + 1) := by
      rw [hw, Nat.factorial_succ, show (n + 1) * n ! = n ! * (n + 1) from Nat.mul_comm _ _, pow_mul]; ring
    have h1 : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have e : a (n + 1) - a n = (((1 + w) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ℚ_[p]) - w) / ((n ! : ℕ) : ℚ_[p]) := by
      show (x ^ ((n + 1)!) - 1) / (((n + 1)! : ℕ) : ℚ_[p]) - (x ^ (n !) - 1) / ((n ! : ℕ) : ℚ_[p]) = _
      rw [hx', Nat.factorial_succ, Nat.cast_mul, ← hw]
      field_simp
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hN)]
    calc _ ≤ p * ‖w‖ ^ 2 := binom_bd wp (n + 1) (Nat.succ_pos n)
      _ ≤ p * (‖((n ! : ℕ) : ℚ_[p])‖ * ‖u‖) ^ 2 := by gcongr
      _ = p * ‖u‖ ^ 2 * ‖((n ! : ℕ) : ℚ_[p])‖ * ‖((n ! : ℕ) : ℚ_[p])‖ := by ring
  have f4 : Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 0) := by
    refine squeeze_zero_norm f3 ?_
    simpa using (ArtinGaloisProofs.ctr.fact_norm_tendsto (p := p)).const_mul (p * ‖u‖ ^ 2)
  have sm : Summable (fun n => a (n + 1) - a n) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rwa [Nat.cofinite_eq_atTop])
  have f5 : Tendsto a atTop (𝓝 (a 0 + ∑' n, (a (n + 1) - a n))) := by
    have t := sm.hasSum.tendsto_sum_nat
    simp only [Finset.sum_range_sub a] at t
    simpa using t.const_add (a 0)
  have f6 : ArtinSoluble.P.padicLogarithm x = a 0 + ∑' n, (a (n + 1) - a n) := by
    unfold ArtinSoluble.P.padicLogarithm; exact f5.limUnder_eq
  have f7 : ‖(a 0 + ∑' n, (a (n + 1) - a n)) - u‖ ≤ p * ‖u‖ ^ 2 :=
    le_of_tendsto' ((f5.sub_const u).norm) f1
  rw [← f6] at f7
  rcases eq_or_ne u 0 with h | h
  · simp [h] at f7 ⊢; simpa [h] using f7
  · have hlt : ‖ArtinSoluble.P.padicLogarithm x - u‖ < ‖u‖ :=
      (f7.trans c2).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 h) q1)
    calc ‖ArtinSoluble.P.padicLogarithm x‖ = ‖(ArtinSoluble.P.padicLogarithm x - u) + u‖ := by rw [sub_add_cancel]
      _ = ‖u‖ := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

lemma norm_eq_of_mem {x : ℤ_[p]} {m : ℕ} (h : x ∈ Ideal.span {(p : ℤ_[p]) ^ m})
    (h' : x ∉ Ideal.span {(p : ℤ_[p]) ^ (m + 1)}) : ‖x‖ = ((p : ℝ)⁻¹) ^ m := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 h
  have hy : ‖y‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one y) (not_lt.1 fun hy => h' ?_)
    rw [Ideal.mem_span_singleton, pow_succ]
    exact mul_dvd_mul_left _ ((PadicInt.norm_lt_one_iff_dvd y).1 hy)
  rw [norm_mul, norm_pow, PadicInt.norm_p, hy, mul_one]

lemma nat_of_norm {N m : ℕ} (h : ‖(N : ℤ_[p])‖ = ((p : ℝ)⁻¹) ^ m) : ∃ M, N = p ^ m * M ∧ ¬ p ∣ M := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hN : N ≠ 0 := by
    rintro rfl; rw [Nat.cast_zero, norm_zero] at h
    exact absurd h.symm (by positivity)
  obtain ⟨v, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.out.one_lt.ne'
  refine ⟨r, ?_, hr⟩
  have hr1 : ‖(r : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hr)).symm
  rw [e] at h; push_cast at h
  rw [norm_mul, norm_pow, PadicInt.norm_p, hr1, mul_one] at h
  have : v = m := pow_right_injective₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)).ne h
  rw [← this]; exact e

lemma norm_appr {x : ℤ_[p]} {m c : ℕ} (hmc : m < c) (h : ‖x‖ = ((p : ℝ)⁻¹) ^ m) :
    ‖((x.appr c : ℕ) : ℤ_[p])‖ = ((p : ℝ)⁻¹) ^ m := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec c x)
  have hlt : ‖((x.appr c : ℕ) : ℤ_[p]) - x‖ < ‖x‖ := by
    rw [norm_sub_rev, hy, norm_mul, norm_pow, PadicInt.norm_p, h]
    refine (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)).trans_lt ?_
    exact pow_lt_pow_right_of_lt_one₀ (inv_pos.2 (by exact_mod_cast hp.out.pos))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)) hmc
  rw [← h, show ((x.appr c : ℕ) : ℤ_[p]) = (((x.appr c : ℕ) : ℤ_[p]) - x) + x by ring,
    PadicInt.norm_add_eq_max_of_ne hlt.ne, max_eq_right hlt.le]

lemma choose_pow_mul (m M k : ℕ) :
    (((p ^ m * M).choose k : ℕ) : ZMod p) = if p ^ m ∣ k then ((M.choose (k / p ^ m) : ℕ) : ZMod p) else 0 := by
  have e : ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (p ^ m * M) =
      Polynomial.expand (ZMod p) (p ^ m) ((1 + Polynomial.X) ^ M) := by
    rw [map_pow, map_add, map_one, Polynomial.expand_X, pow_mul, add_pow_char_pow, one_pow]
  have := congrArg (Polynomial.coeff · k) e
  rw [Polynomial.coeff_expand (pow_pos hp.out.pos m), Polynomial.coeff_one_add_X_pow] at this
  simpa [Polynomial.coeff_one_add_X_pow] using this

end ArtinGaloisProofs.theta178

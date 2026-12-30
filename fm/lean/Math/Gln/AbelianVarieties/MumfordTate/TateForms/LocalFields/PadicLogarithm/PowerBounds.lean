import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicLogarithm.TensorLinearization

namespace MumfordTateTateForms

open IsUltrametricDist Filter Topology

variable {n : ℕ} {p : ℕ} [Fact p.Prime]

theorem clog_consts (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p ∧ 0 ≤ ((p : ℝ) ^ 2)⁻¹ ∧
    ((p : ℝ) ^ 2)⁻¹ ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ 0 < (p : ℝ)⁻¹ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨hp, by positivity, ?_, inv_lt_one_of_one_lt₀ hp, by positivity⟩
  apply inv_anti₀ (by positivity); nlinarith

theorem clog_norm_one {u : ℚ_[p]} (hu : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have h : ‖u - 1‖ ≠ ‖(1 : ℚ_[p])‖ := by rw [norm_one]; exact hu.ne
  have := norm_add_eq_max_of_norm_ne_norm h
  rw [sub_add_cancel, norm_one, max_eq_right hu.le] at this
  exact this

theorem clog_pow_sc {u : ℚ_[p]} {c : ℝ} (hc : c ≤ 1) (hu : ‖u - 1‖ ≤ c) (j : ℕ) :
    ‖u ^ j - 1‖ ≤ c := by
  have h := clog_binom_sc (e := u - 1) (hu.trans hc) j
  have h' : (1 + (u - 1)) = u := by ring
  rw [h'] at h
  have e : u ^ j - 1 = (u ^ j - 1 - j * (u - 1)) + j * (u - 1) := by ring
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le (h.trans ?_) ?_)
  · rw [sq]; exact (mul_le_of_le_one_left (norm_nonneg _) (hu.trans hc)).trans hu
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (clog_nat_norm_le j)).trans hu

theorem clog_norm_ppow_inv (m : ℕ) : ‖((p : ℚ_[p]) ^ m)⁻¹‖ = (((p : ℝ)⁻¹) ^ m)⁻¹ := by
  rw [norm_inv, norm_pow, Padic.norm_p]

theorem clog_norm_ev_pow_sub (R : Matrix (Fin n) (Fin n) ℚ_[p]) (u : ℚ_[p])
    (hR : entriesNormLe₂ ((p : ℝ) ^ 2)⁻¹ (R - 1)) (hu : ‖u - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹)
    {J : Type} [Fintype J] [DecidableEq J] (w : (J → Fin n) → ℚ_[p]) (m : ℕ) :
    ‖ev w (R ^ m) - u ^ m • w‖ = ‖(m : ℚ_[p])‖ * ‖ev w R - u • w‖ := by
  obtain ⟨hp, hc0, hcr, hr1, hr0⟩ := clog_consts p
  have hc1 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := hcr.trans hr1.le
  have hu1 : ‖u‖ = 1 := clog_norm_one (hu.trans_lt (hcr.trans_lt hr1))
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  set T : Module.End ℚ_[p] ((J → Fin n) → ℚ_[p]) := u⁻¹ • clogEv J R with hT_def
  have hTpow : ∀ k v, (T ^ k) v = (u⁻¹) ^ k • ev v (R ^ k) := by
    intro k v; rw [hT_def, smul_pow, LinearMap.smul_apply, clog_ev_pow]
  have happrox : ∀ v : (J → Fin n) → ℚ_[p], ‖ev v R - v‖ ≤ ((p : ℝ) ^ 2)⁻¹ * ‖v‖ := by
    intro v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun I => ?_
    have h := (clog_ev_approx v hc0 hc1 hR I).2
    rw [add_sub_cancel] at h
    rw [Pi.sub_apply, mul_comm]; exact h
  have hT : ∀ v, ‖T v - v‖ ≤ ((p : ℝ) ^ 2)⁻¹ * ‖v‖ := by
    intro v
    have e : T v - v = u⁻¹ • ((ev v R - v) - (u - 1) • v) := by
      rw [hT_def, LinearMap.smul_apply]
      show u⁻¹ • ev v R - v = _
      rw [smul_sub, smul_sub, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hu0, sub_smul, one_smul]
      abel
    rw [e, norm_smul, norm_inv, hu1, inv_one, one_mul]
    rw [sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le (happrox v) ?_)
    rw [norm_neg, norm_smul]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have key : ∀ k, ev w (R ^ k) - u ^ k • w = u ^ k • ((T ^ k) w - w) := by
    intro k
    rw [hTpow, smul_sub, smul_smul, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, one_smul]
  have k1 := key 1
  simp only [pow_one] at k1
  rw [key m, k1, norm_smul, norm_smul, norm_pow, hu1, one_pow, one_mul, one_mul,
    clog_pow_sub_eq T hT m w]

theorem clog_mat_bound (R : Matrix (Fin n) (Fin n) ℚ_[p])
    (hR : entriesNormLe₂ ((p : ℝ) ^ 2)⁻¹ (R - 1)) (m : ℕ) :
    entriesNormLe₂ (((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ m) (R ^ (p ^ m) - 1) := by
  obtain ⟨hp, hc0, hcr, hr1, hr0⟩ := clog_consts p
  set c := ((p : ℝ) ^ 2)⁻¹
  set r := (p : ℝ)⁻¹
  induction m with
  | zero => simpa using hR
  | succ m ih =>
    have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hcm0 : 0 ≤ c * r ^ m := by positivity
    have hcm : c * r ^ m ≤ r := (mul_le_of_le_one_right hc0 hrm).trans hcr
    have hb := clog_binom_mat hcm0 (hcm.trans hr1.le) ih p
    have e : R ^ (p ^ (m + 1)) - 1 = (p : ℚ_[p]) • (R ^ (p ^ m) - 1)
        + ((1 + (R ^ (p ^ m) - 1)) ^ p - 1 - (p : ℚ_[p]) • (R ^ (p ^ m) - 1)) := by
      have h1 : 1 + (R ^ (p ^ m) - 1) = R ^ (p ^ m) := by abel
      rw [h1, ← pow_mul, ← pow_succ]; abel
    rw [e]
    refine entriesNormLe_add (entriesNormLe_mono ?_ (entriesNormLe_smul _ ih)) (entriesNormLe_mono ?_ hb)
    · rw [Padic.norm_p, pow_succ]; apply le_of_eq; ring
    · calc (c * r ^ m) ^ 2 ≤ c * r ^ m * r := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hcm hcm0
        _ = c * r ^ (m + 1) := by ring

theorem clog_sc_bound (u : ℚ_[p]) (hu : ‖u - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) (m : ℕ) :
    ‖u ^ (p ^ m) - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
  obtain ⟨hp, hc0, hcr, hr1, hr0⟩ := clog_consts p
  set c := ((p : ℝ) ^ 2)⁻¹
  set r := (p : ℝ)⁻¹
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hcm0 : 0 ≤ c * r ^ m := by positivity
    have hcm : c * r ^ m ≤ r := (mul_le_of_le_one_right hc0 hrm).trans hcr
    have hb := clog_binom_sc (e := u ^ (p ^ m) - 1) (ih.trans (hcm.trans hr1.le)) p
    have e : u ^ (p ^ (m + 1)) - 1 = (p : ℚ_[p]) * (u ^ (p ^ m) - 1)
        + ((1 + (u ^ (p ^ m) - 1)) ^ p - 1 - (p : ℚ_[p]) * (u ^ (p ^ m) - 1)) := by
      rw [pow_succ, pow_mul]; ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ (hb.trans ?_))
    · rw [norm_mul, Padic.norm_p, pow_succ]
      calc r * ‖u ^ p ^ m - 1‖ ≤ r * (c * r ^ m) := mul_le_mul_of_nonneg_left ih hr0.le
        _ = c * (r ^ m * r) := by ring
    · calc ‖u ^ p ^ m - 1‖ ^ 2 ≤ (c * r ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ih 2
        _ ≤ c * r ^ m * r := by rw [sq]; exact mul_le_mul_of_nonneg_left hcm hcm0
        _ = c * r ^ (m + 1) := by ring

end MumfordTateTateForms

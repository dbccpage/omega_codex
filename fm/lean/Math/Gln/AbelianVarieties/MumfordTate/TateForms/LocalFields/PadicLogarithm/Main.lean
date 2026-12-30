import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicLogarithm.CauchySequence

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

open IsUltrametricDist Filter Topology in
theorem clog_tendsto (p : ℕ) [Fact p.Prime] (R : Matrix (Fin n) (Fin n) ℚ_[p]) (u : ℚ_[p])
    (hR : entriesNormLe₂ ((p : ℝ) ^ 2)⁻¹ (R - 1)) (hu : ‖u - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹)
    (X : Matrix (Fin n) (Fin n) ℚ_[p]) (x : ℚ_[p])
    (hX : ∀ i j, Tendsto (fun m : ℕ => (((p : ℚ_[p]) ^ m)⁻¹ • (R ^ (p ^ m) - 1)) i j) atTop
      (𝓝 (X i j)))
    (hx : Tendsto (fun m : ℕ => ((p : ℚ_[p]) ^ m)⁻¹ * (u ^ (p ^ m) - 1)) atTop (𝓝 x))
    {J : Type} [Fintype J] [DecidableEq J] (j : ℕ) (w : (J → Fin n) → ℚ_[p]) :
    Tendsto (fun m : ℕ => ((p : ℚ_[p]) ^ m)⁻¹ • (ev w (R ^ (p ^ m)) - (u ^ j) ^ (p ^ m) • w))
      atTop (𝓝 (der X w - ((j : ℚ_[p]) * x) • w)) := by
  obtain ⟨hp, hc0, hcr, hr1, hr0⟩ := clog_consts p
  set c := ((p : ℝ) ^ 2)⁻¹
  set r := (p : ℝ)⁻¹
  rw [tendsto_pi_nhds]
  intro I
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hg : Tendsto (fun m : ℕ => der (((p : ℚ_[p]) ^ m)⁻¹ • (R ^ (p ^ m) - 1)) w I
      - j * (((p : ℚ_[p]) ^ m)⁻¹ * (u ^ (p ^ m) - 1)) * w I) atTop
      (𝓝 (der X w I - j * x * w I)) :=
    (clog_der_tendsto _ X hX w I).sub ((hx.const_mul _).mul_const _)
  have hK : Tendsto (fun m : ℕ => ‖w‖ * c ^ 2 * r ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (‖w‖ * c ^ 2)
  have hd : Tendsto (fun m : ℕ => ((p : ℚ_[p]) ^ m)⁻¹ * (ev w (R ^ (p ^ m)) I
      - (u ^ j) ^ (p ^ m) * w I) - (der (((p : ℚ_[p]) ^ m)⁻¹ • (R ^ (p ^ m) - 1)) w I
      - j * (((p : ℚ_[p]) ^ m)⁻¹ * (u ^ (p ^ m) - 1)) * w I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) hK
    have hEb := clog_mat_bound R hR m
    have heb := clog_sc_bound u hu m
    have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hcm0 : 0 ≤ c * r ^ m := by positivity
    have hcm1 : c * r ^ m ≤ 1 := (mul_le_of_le_one_right hc0 hrm).trans (hcr.trans hr1.le)
    have hA := (clog_ev_approx w hcm0 hcm1 hEb I).1
    have hB := clog_binom_sc (e := u ^ (p ^ m) - 1) (heb.trans hcm1) j
    have hRm : R ^ (p ^ m) = 1 + (R ^ (p ^ m) - 1) := by abel
    have hum : (u ^ j) ^ (p ^ m) = (1 + (u ^ (p ^ m) - 1)) ^ j := by
      rw [show (1 + (u ^ (p ^ m) - 1)) = u ^ (p ^ m) by ring, ← pow_mul, ← pow_mul, mul_comm]
    have key : ((p : ℚ_[p]) ^ m)⁻¹ * (ev w (R ^ (p ^ m)) I - (u ^ j) ^ (p ^ m) * w I)
        - (der (((p : ℚ_[p]) ^ m)⁻¹ • (R ^ (p ^ m) - 1)) w I
          - j * (((p : ℚ_[p]) ^ m)⁻¹ * (u ^ (p ^ m) - 1)) * w I)
        = ((p : ℚ_[p]) ^ m)⁻¹ * ((ev w (1 + (R ^ (p ^ m) - 1)) I - w I
            - der (R ^ (p ^ m) - 1) w I)
          + -(((1 + (u ^ (p ^ m) - 1)) ^ j - 1 - j * (u ^ (p ^ m) - 1)) * w I)) := by
      rw [clog_der_smul, hum, ← hRm]
      ring
    rw [key, norm_mul, clog_norm_ppow_inv]
    have hb2 : ‖ev w (1 + (R ^ (p ^ m) - 1)) I - w I - der (R ^ (p ^ m) - 1) w I
        + -(((1 + (u ^ (p ^ m) - 1)) ^ j - 1 - j * (u ^ (p ^ m) - 1)) * w I)‖
        ≤ ‖w‖ * (c * r ^ m) ^ 2 := by
      refine (norm_add_le_max _ _).trans (max_le hA ?_)
      rw [norm_neg, norm_mul, mul_comm]
      exact mul_le_mul (norm_le_pi_norm w I) (hB.trans (pow_le_pow_left₀ (norm_nonneg _) heb 2))
        (norm_nonneg _) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left hb2 (by positivity)).trans (le_of_eq ?_)
    have hq : r ^ m ≠ 0 := pow_ne_zero _ hr0.ne'
    calc (r ^ m)⁻¹ * (‖w‖ * (c * r ^ m) ^ 2) = ‖w‖ * c ^ 2 * r ^ m * ((r ^ m)⁻¹ * r ^ m) := by
          ring
      _ = ‖w‖ * c ^ 2 * r ^ m := by rw [inv_mul_cancel₀ hq, mul_one]
  have := hg.add hd
  rw [add_zero] at this
  exact this.congr fun m => by ring

open Filter Topology in
theorem exists_padic_log (p : ℕ) [Fact p.Prime] (R : Matrix (Fin n) (Fin n) ℚ_[p]) (u : ℚ_[p])
    (hR : ∀ i j, ‖(R - 1) i j‖ ≤ ((p : ℝ) ^ 2)⁻¹) (hu : ‖u - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) :
    ∃ (X : Matrix (Fin n) (Fin n) ℚ_[p]) (x : ℚ_[p]),
      ∀ (J : Type) [Fintype J] [DecidableEq J] (j : ℕ) (w : (J → Fin n) → ℚ_[p]),
        ev w R = u ^ j • w ↔ der X w = (j * x) • w := by
  obtain ⟨hp, hc0, hcr, hr1, hr0⟩ := clog_consts p
  choose X hX using fun i j => cauchySeq_tendsto_of_complete (clog_mat_cauchy R hR i j)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (clog_sc_cauchy u hu)
  refine ⟨X, x, fun J _ _ j w => ?_⟩
  have hT := clog_tendsto p R u hR hu X x hX hx j w
  have huj : ‖u ^ j - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ := clog_pow_sc (hcr.trans hr1.le) hu j
  constructor
  · intro h
    have hpow : ∀ k, ev w (R ^ k) = (u ^ j) ^ k • w := by
      intro k
      rw [← clog_ev_pow]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul]
        show (u ^ j) ^ k • ev w R = _
        rw [h, smul_smul, pow_succ]
    have h0 : (fun m : ℕ => ((p : ℚ_[p]) ^ m)⁻¹ • (ev w (R ^ (p ^ m)) - (u ^ j) ^ (p ^ m) • w))
        = fun _ => 0 := by
      funext m; rw [hpow, sub_self, smul_zero]
    rw [h0] at hT
    have := tendsto_nhds_unique tendsto_const_nhds hT
    exact sub_eq_zero.mp this.symm
  · intro h
    rw [h, sub_self] at hT
    have hn := hT.norm
    rw [norm_zero] at hn
    have hc : ∀ m : ℕ, ‖((p : ℚ_[p]) ^ m)⁻¹ • (ev w (R ^ (p ^ m)) - (u ^ j) ^ (p ^ m) • w)‖
        = ‖ev w R - u ^ j • w‖ := by
      intro m
      rw [norm_smul, clog_norm_ev_pow_sub R (u ^ j) hR huj w (p ^ m), clog_norm_ppow_inv,
        Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr0.ne'),
        one_mul]
    simp only [hc] at hn
    have := tendsto_nhds_unique tendsto_const_nhds hn
    exact sub_eq_zero.mp (norm_eq_zero.mp this)

theorem norm_ev_pow_sub (p : ℕ) [Fact p.Prime] (R : Matrix (Fin n) (Fin n) ℚ_[p]) (u : ℚ_[p])
    (hR : ∀ i j, ‖(R - 1) i j‖ ≤ ((p : ℝ) ^ 2)⁻¹) (hu : ‖u - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹)
    {J : Type} [Fintype J] [DecidableEq J] (w : (J → Fin n) → ℚ_[p]) (m : ℕ) :
    ‖ev w (R ^ m) - u ^ m • w‖ = ‖(m : ℚ_[p])‖ * ‖ev w R - u • w‖ :=
  clog_norm_ev_pow_sub R u hR hu w m

end MumfordTateTateForms

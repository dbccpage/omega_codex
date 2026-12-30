import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
namespace hls

theorem two_rpow {A : ℝ≥0∞} (h0 : A ≠ 0) (h1 : A ≠ ∞) : ∃ α : ℝ, A = 2 ^ α := by
  refine ⟨Real.logb 2 A.toReal, ?_⟩
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (ENNReal.toReal_pos h0 h1),
    ENNReal.ofReal_toReal h1]

def ker (z : ℝ) (A u : ℝ≥0∞) : ℝ≥0∞ := A * (u⁻¹ * min ((A * u) ^ z) ((A * u) ^ (-1 : ℝ)))

theorem point {z : ℝ} (z0 : 0 < z) (z1 : z < 1) {A B u : ℝ≥0∞} (A1 : A ≠ ∞) (B1 : B ≠ ∞) (u0 : u ≠ 0) (u1 : u ≠ ∞) :
    A ^ ((1 + z) / 2) * (B ^ ((1 + z) / 2) * u ^ (z - 1)) ≤ A * B + (ker z A u + ker z B u) := by
  have hθ : 0 < (1 + z) / 2 := by linarith
  rcases eq_or_ne A 0 with rfl | A0
  · simp [ENNReal.zero_rpow_of_pos hθ]
  rcases eq_or_ne B 0 with rfl | B0
  · simp [ENNReal.zero_rpow_of_pos hθ]
  obtain ⟨α, rfl⟩ := two_rpow A0 A1
  obtain ⟨β, rfl⟩ := two_rpow B0 B1
  obtain ⟨υ, rfl⟩ := two_rpow u0 u1
  have e : ∀ x y : ℝ, (2 : ℝ≥0∞) ^ x * 2 ^ y = 2 ^ (x + y) := fun x y => (ENNReal.rpow_add x y (by norm_num) (by norm_num)).symm
  have m : ∀ {x y : ℝ}, x ≤ y → (2 : ℝ≥0∞) ^ x ≤ 2 ^ y := fun h => ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) h
  simp only [ker, mul_min, ← ENNReal.rpow_neg, e, ← ENNReal.rpow_mul]
  rcases le_total 0 (α + β + 2 * υ) with h | h
  · exact le_add_right (m (by nlinarith))
  rcases le_total β α with h' | h'
  · exact le_add_left (le_add_right (le_min (m (by nlinarith)) (m (by nlinarith))))
  · exact le_add_left (le_add_left (le_min (m (by nlinarith)) (m (by nlinarith))))

theorem half (L : LF τ d Kp) {z : ℝ} {C : ℝ≥0∞} (hC : ∀ r : ℝ≥0∞, 0 < r → r < ∞ → ∫⁻ t, min ((r * md d t) ^ z) ((r * md d t) ^ (-1 : ℝ)) ∂dm τ d ≤ C)
    {A : K → ℝ≥0∞} (hA : Measurable A) (iA : ∫⁻ x, A x ∂τ ≤ 1) : ∫⁻ x, ∫⁻ y, ker z (A x) (md d (y - x)) ∂τ ∂τ ≤ C := by
  have := L.haar
  have hm := measurable_modulus₂ (K := K) (d := d)
  calc _ ≤ ∫⁻ x, A x * C ∂τ := by
        refine lintegral_mono_ae ((ae_lt_top hA (iA.trans_lt ENNReal.one_lt_top).ne).mono fun x hx => ?_)
        rcases eq_or_ne (A x) 0 with h | h
        · simp [ker, h]
        rw [lintegral_sub_right_eq_self (fun y => ker z (A x) (md d y))]
        simp only [ker]
        rw [lintegral_const_mul' _ _ hx.ne, ← lintegral_mulHaar (by fun_prop)]
        exact mul_le_mul_right (hC _ h.bot_lt hx) _
    _ ≤ C := by rw [lintegral_mul_const _ hA]; exact mul_le_of_le_one_left' iA

theorem R1_meas (L : LF τ d Kp) (s : ℝ) {f : K → ℝ≥0∞} (hf : Measurable f) : Measurable (R1 τ d s f) := by
  have := sig L
  have hm := measurable_modulus₂ (K := K) (d := d)
  exact Measurable.lintegral_prod_right (f := fun x y : K => f y * md d (y - x) ^ (s - 1)) (by fun_prop)

theorem core (L : LF τ d Kp) (h1 : St_line τ d) {z : ℝ} (z0 : 0 < z) (z1 : z < 1) : ∃ C < ∞, C ≠ 0 ∧ ∀ F Φ : K → ℝ≥0∞, Measurable F → Measurable Φ →
    ∫⁻ x, F x ^ (2 / (1 + z)) ∂τ ≤ 1 → ∫⁻ x, Φ x ^ (2 / (1 + z)) ∂τ ≤ 1 → ∫⁻ x, F x * R1 τ d z Φ x ∂τ ≤ C := by
  obtain ⟨C, C1, hC⟩ := h1.2.2 z z0 1 one_pos
  have := sig L
  have hm := measurable_modulus₂ (K := K) (d := d)
  refine ⟨1 + (C + C), by simpa using C1, by simp, fun F Φ hF hΦ iF iΦ => ?_⟩
  have e : ∀ x : ℝ≥0∞, (x ^ (2 / (1 + z))) ^ ((1 + z) / 2) = x := fun x => by
    rw [← ENNReal.rpow_mul, show 2 / (1 + z) * ((1 + z) / 2) = 1 by field_simp, ENNReal.rpow_one]
  obtain ⟨A, hA'⟩ : ∃ A : K → ℝ≥0∞, A = fun x => F x ^ (2 / (1 + z)) := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B : K → ℝ≥0∞, B = fun x => Φ x ^ (2 / (1 + z)) := ⟨_, rfl⟩
  have hA : Measurable A := by rw [hA']; fun_prop
  have hB : Measurable B := by rw [hB']; fun_prop
  have iA : ∫⁻ x, A x ∂τ ≤ 1 := by rw [hA']; exact iF
  have iB : ∫⁻ x, B x ∂τ ≤ 1 := by rw [hB']; exact iΦ
  have k1 : Measurable fun p : K × K => ker z (A p.1) (md d (p.2 - p.1)) := by unfold ker; fun_prop
  have k2 : Measurable fun p : K × K => ker z (B p.2) (md d (p.1 - p.2)) := by unfold ker; fun_prop
  calc _ ≤ ∫⁻ x, A x + (∫⁻ y, ker z (A x) (md d (y - x)) ∂τ + ∫⁻ y, ker z (B y) (md d (x - y)) ∂τ) ∂τ := by
        refine lintegral_mono_ae ((ae_lt_top hA (iA.trans_lt ENNReal.one_lt_top).ne).mono fun x hx => ?_)
        calc _ ≤ ∫⁻ y, A x * B y + (ker z (A x) (md d (y - x)) + ker z (B y) (md d (x - y))) ∂τ := by
              rw [R1, ← lintegral_const_mul _ (by fun_prop)]
              refine lintegral_mono_ae ?_
              filter_upwards [ae_lt_top hB (iB.trans_lt ENNReal.one_lt_top).ne, ae_ne L x] with y hy hyx
              have := point z0 z1 hx.ne hy.ne (md_ne_zero_of_ne_zero (d := d) (sub_ne_zero.2 hyx)) (md_apply_ne_top _)
              rw [← neg_sub y x, modulus_neg]
              refine le_trans (le_of_eq ?_) this
              simp only [hA', hB', e]
          _ ≤ _ := by
              rw [lintegral_add_left (by fun_prop), lintegral_add_left (by unfold ker; fun_prop), lintegral_const_mul _ hB]
              gcongr
              exact mul_le_of_le_one_right' iB
    _ ≤ _ := by
        rw [lintegral_add_left hA, lintegral_add_left (Measurable.lintegral_prod_right' k1),
          lintegral_lintegral_swap (f := fun x y => ker z (B y) (md d (x - y))) k2.aemeasurable]
        gcongr
        exacts [half L hC hA iA, half L hC hB iB]
end hls
open hls

theorem hls (L : LF τ d Kp) (h1 : St_line τ d) (h2 : St_dual) : HardyLittlewoodSobolev τ d := by
  rintro z ⟨z0, z1⟩
  obtain ⟨C, C1, C0, hC⟩ := core L h1 z0 z1
  have := sig L
  have hm := measurable_modulus₂ (K := K) (d := d)
  have p0 : 0 < 2 / (1 + z) := by positivity
  have w0 : 0 < 1 - z := by linarith
  have P0 : 0 < 2 / (1 - z) := by positivity
  have hc : (2 / (1 + z)).HolderConjugate (2 / (1 - z)) := ⟨by rw [inv_div, inv_div]; ring, p0, P0⟩
  have e : ∀ x : ℝ≥0∞, (x ^ (2 / (1 - z))) ^ ((1 - z) / 2) = x := fun x => by
    rw [← ENNReal.rpow_mul, show 2 / (1 - z) * ((1 - z) / 2) = 1 by field_simp, ENNReal.rpow_one]
  refine ⟨C, C1, fun f hf => ?_⟩
  generalize hI : ∫⁻ x, f x ^ (2 / (1 + z)) ∂τ = I
  rcases eq_or_ne I ∞ with rfl | I1
  · rw [ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top C0]; exact le_top
  rcases eq_or_ne I 0 with rfl | I0
  · rw [lintegral_eq_zero_iff (by fun_prop)] at hI
    have : ∀ x, R1 τ d z f x = 0 := fun x => by
      rw [R1, lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [hI] with y hy
      have : f y = 0 := (ENNReal.rpow_eq_zero_iff_of_pos p0).1 hy
      simp [this]
    simp only [this, ENNReal.zero_rpow_of_pos P0, lintegral_zero]
    rw [ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  obtain ⟨N, hN⟩ : ∃ N, N = I ^ ((1 + z) / 2) := ⟨_, rfl⟩
  have N0 : N ≠ 0 := by rw [hN]; exact (ENNReal.rpow_pos I0.bot_lt I1).ne'
  have N1 : N ≠ ∞ := by rw [hN]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) I1
  have hΦ : Measurable fun x => N⁻¹ * f x := by fun_prop
  have iΦ : ∫⁻ x, (N⁻¹ * f x) ^ (2 / (1 + z)) ∂τ ≤ 1 := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ p0.le]
    rw [lintegral_const_mul _ (by fun_prop), hI, ENNReal.inv_rpow, hN, ← ENNReal.rpow_mul, show (1 + z) / 2 * (2 / (1 + z)) = 1 by field_simp, ENNReal.rpow_one]
    exact ENNReal.inv_mul_le_one _
  have hR := R1_meas L z hΦ
  have k := h2 K τ _ _ _ C hc hR fun F hF iF => hC F _ hF hΦ iF iΦ
  have r : ∀ x, R1 τ d z f x = N * R1 τ d z (fun x => N⁻¹ * f x) x := fun x => by
    rw [R1, R1, ← lintegral_const_mul' _ _ N1]
    refine lintegral_congr fun y => ?_
    rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel N0 N1, one_mul]
  simp only [r, ENNReal.mul_rpow_of_nonneg _ _ P0.le]
  rw [lintegral_const_mul _ (by fun_prop), ← hN, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), e, mul_comm, ← e C]
  gcongr
end GeneralLinearForms.KunzeStein

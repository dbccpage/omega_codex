import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
namespace step

theorem R1_meas (L : LF τ d Kp) (s : ℝ) {f : K → ℝ≥0∞} (hf : Measurable f) : Measurable (R1 τ d s f) := by
  have := sig L
  have hm := measurable_modulus₂ (K := K) (d := d)
  exact Measurable.lintegral_prod_right (f := fun x y : K => f y * md d (y - x) ^ (s - 1)) (by fun_prop)

theorem tri (k : ℕ) (s t : K) : md d (s - t) ^ k ≤ 2 ^ (d * k) * (md d s ^ k + md d t ^ k) := by
  simp only [md, ← pow_mul]
  refine (pow_le_pow_left' enorm_sub_le _).trans ?_
  rcases le_total ‖s‖ₑ ‖t‖ₑ with h | h
  · calc _ ≤ (2 * ‖t‖ₑ) ^ (d * k) := by rw [two_mul]; gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_self
  · calc _ ≤ (2 * ‖s‖ₑ) ^ (d * k) := by rw [two_mul]; gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_self_add

theorem R1_nat (k : ℕ) (g : K → ℝ≥0∞) (x : K) : R1 τ d ((k + 1 : ℕ) : ℝ) g x = ∫⁻ y, g y * md d (y - x) ^ k ∂τ := by
  simp [R1]

theorem far (k : ℕ) {g : K → ℝ≥0∞} (hg : Measurable g) (x x₀ : K) :
    md d (x - x₀) ^ k * ∫⁻ y, g y ∂τ ≤ 2 ^ (d * k) * (R1 τ d ((k + 1 : ℕ) : ℝ) g x₀ + R1 τ d ((k + 1 : ℕ) : ℝ) g x) := by
  have hm := measurable_modulus₂ (K := K) (d := d)
  rw [R1_nat, R1_nat, ← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ hg, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun y => ?_
  have := tri (d := d) k (y - x₀) (y - x)
  rw [sub_sub_sub_cancel_left] at this
  beta_reduce
  rw [← mul_add, mul_left_comm, mul_comm]
  gcongr

theorem le_div_mul {a b : ℝ≥0∞} (h : a / b ≠ ∞) (hb : b ≠ ∞) : a = a / b * b := by
  rcases eq_or_ne b 0 with rfl | b0
  · rcases eq_or_ne a 0 with rfl | a0
    · simp
    · exact absurd (ENNReal.div_zero a0) h
  · rw [ENNReal.div_mul_cancel b0 hb]

theorem holder {z : ℝ} (z0 : 0 < z) (z1 : z < 1) {F G : K → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) {C D X : ℝ≥0∞} (hD : ∫⁻ y, G y ∂τ ≤ D)
    (hX : X ^ ((1 - z) / 2) ≤ C * (∫⁻ y, (F y * G y ^ z) ^ (2 / (1 + z)) ∂τ) ^ ((1 + z) / 2)) :
    X ≤ (C * D ^ z) ^ (2 / (1 - z)) * ∫⁻ y, F y ^ (2 / (1 - z)) ∂τ := by
  have w0 : 0 < 1 - z := by linarith
  have H := ENNReal.lintegral_mul_norm_pow_le (μ := τ) (f := fun y => F y ^ (2 / (1 - z))) (g := G) (by fun_prop) hG.aemeasurable
    (p := (1 - z) / (1 + z)) (q := z * (2 / (1 + z))) (by positivity) (by positivity) (by field_simp; ring)
  have e : ∀ y, (F y * G y ^ z) ^ (2 / (1 + z)) = (F y ^ (2 / (1 - z))) ^ ((1 - z) / (1 + z)) * G y ^ (z * (2 / (1 + z))) := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 2 / (1 - z) * ((1 - z) / (1 + z)) = 2 / (1 + z) by field_simp]
  simp only [e] at hX
  generalize ∫⁻ y, F y ^ (2 / (1 - z)) ∂τ = I at H ⊢
  rw [← ENNReal.rpow_le_rpow_iff (z := (1 - z) / 2) (by positivity)]
  refine hX.trans ?_
  calc _ ≤ C * (I ^ ((1 - z) / (1 + z)) * D ^ (z * (2 / (1 + z)))) ^ ((1 + z) / 2) := by
        gcongr
        exact H.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ I (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 - z) / (1 + z) * ((1 + z) / 2) = (1 - z) / 2 by field_simp, show z * (2 / (1 + z)) * ((1 + z) / 2) = z by field_simp,
          show 2 / (1 - z) * ((1 - z) / 2) = 1 by field_simp, ENNReal.rpow_one, mul_assoc, mul_comm (D ^ z)]

theorem piece (L : LF τ d Kp) {z : ℝ} (z0 : 0 < z) (z1 : z < 1) (k : ℕ) {C : ℝ≥0∞}
    (hC : ∀ f : K → ℝ≥0∞, Measurable f → (∫⁻ x, R1 τ d z f x ^ (2 / (1 - z)) ∂τ) ^ ((1 - z) / 2) ≤ C * (∫⁻ x, f x ^ (2 / (1 + z)) ∂τ) ^ ((1 + z) / 2))
    {f g : K → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (fin : ∀ᵐ y ∂τ, f y / g y ^ z ≠ ∞) {x₀ : K}
    (J0 : R1 τ d ((k + 1 : ℕ) : ℝ) g x₀ ≠ 0) (J1 : R1 τ d ((k + 1 : ℕ) : ℝ) g x₀ ≠ ∞) {S : Set K} (mS : MeasurableSet S)
    (hS : ∀ x ∈ S, R1 τ d ((k + 1 : ℕ) : ℝ) g x₀ ≤ 2 * R1 τ d ((k + 1 : ℕ) : ℝ) g x ∧ R1 τ d ((k + 1 : ℕ) : ℝ) g x ≠ ∞) :
    ∫⁻ x in S, (R1 τ d (z * (k + 1 : ℕ)) f x / R1 τ d ((k + 1 : ℕ) : ℝ) g x ^ z) ^ (2 / (1 - z)) ∂τ ≤
      (C * (2 ^ (d * k) * (2 + 2 ^ (d * k) * 3)) ^ z) ^ (2 / (1 - z)) * ∫⁻ x, (f x / g x ^ z) ^ (2 / (1 - z)) ∂τ := by
  have hm := measurable_modulus₂ (K := K) (d := d)
  have w0 : 0 < 1 - z := by linarith
  have hfar := fun x => far (τ := τ) (d := d) k hg x x₀
  have htri := tri (K := K) (d := d) k
  have c1 : (2 : ℝ≥0∞) ^ (d * k) ≠ ∞ := by finiteness
  generalize (2 : ℝ≥0∞) ^ (d * k) = c at *
  have hJ := R1_nat (τ := τ) (d := d) k g
  generalize R1 τ d ((k + 1 : ℕ) : ℝ) g = J at *
  generalize hM : ∫⁻ y, g y ∂τ = M at *
  rcases eq_or_ne M ∞ with rfl | M1
  · rw [setLIntegral_measure_zero]
    · exact zero_le
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_ne L x₀] with x hx hxS
    have := hfar x
    rw [ENNReal.mul_top (pow_ne_zero _ (md_ne_zero_of_ne_zero (sub_ne_zero.2 hx))), top_le_iff] at this
    exact ENNReal.mul_ne_top c1 (ENNReal.add_ne_top.2 ⟨J1, (hS x hxS).2⟩) this
  have M0 : M ≠ 0 := by
    rintro rfl
    rw [lintegral_eq_zero_iff hg] at hM
    apply J0
    rw [hJ, lintegral_eq_zero_iff (by fun_prop)]
    filter_upwards [hM] with y hy
    simp [show g y = 0 from hy]
  have hD : ∫⁻ y, c * (2 * (J x₀)⁻¹ * (g y * md d (y - x₀) ^ k) + c * 3 * M⁻¹ * g y) ∂τ ≤ c * (2 + c * 3) := by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ hg, ← hJ, hM,
      mul_assoc, mul_assoc (c * 3), ENNReal.inv_mul_cancel J0 J1, ENNReal.inv_mul_cancel M0 M1, mul_one, mul_one]
  refine le_trans ?_ (holder (F := fun y => f y / g y ^ z) z0 z1 (by fun_prop) (by fun_prop) hD (hC _ (by fun_prop)))
  refine le_trans (setLIntegral_mono' mS fun x hx => ?_) (setLIntegral_le_lintegral S _)
  refine ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul ?_) (by positivity)
  rw [R1, R1, ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [fin, ae_lt_top hg (hM ▸ M1), ae_ne L x] with y h1 h2 h3
  have a1 : 1 ≤ 2 * (J x₀)⁻¹ * J x := by
    rw [← ENNReal.inv_mul_cancel J0 J1, mul_comm 2, mul_assoc]
    gcongr
    exact (hS x hx).1
  have a2 : md d (x - x₀) ^ k ≤ c * 3 * M⁻¹ * J x := by
    rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl M0) (Or.inl M1), mul_assoc]
    refine (hfar x).trans ?_
    gcongr
    calc _ ≤ 2 * J x + J x := by gcongr; exact (hS x hx).1
      _ = _ := by ring
  have a3 : g y * md d (y - x) ^ k ≤ c * (2 * (J x₀)⁻¹ * (g y * md d (y - x₀) ^ k) + c * 3 * M⁻¹ * g y) * J x := by
    have := htri (y - x₀) (x - x₀)
    rw [sub_sub_sub_cancel_right] at this
    calc _ ≤ g y * (c * (1 * md d (y - x₀) ^ k + md d (x - x₀) ^ k)) := by rw [one_mul]; gcongr
      _ ≤ g y * (c * (2 * (J x₀)⁻¹ * J x * md d (y - x₀) ^ k + c * 3 * M⁻¹ * J x)) := by gcongr
      _ = _ := by ring
  calc _ = f y / g y ^ z * (g y * md d (y - x) ^ k) ^ z * md d (y - x) ^ (z - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ z0.le, ← mul_assoc, ← le_div_mul h1 (ENNReal.rpow_ne_top_of_nonneg z0.le h2.ne), mul_assoc, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ (md_ne_zero_of_ne_zero (sub_ne_zero.2 h3)) (md_apply_ne_top _)]
        congr 2
        push_cast; ring
    _ ≤ _ := by
        rw [mul_right_comm _ _ (J x ^ z), mul_assoc _ _ (J x ^ z), ← ENNReal.mul_rpow_of_nonneg _ _ z0.le]
        gcongr
end step
open step

theorem step (L : LF τ d Kp) (h : HardyLittlewoodSobolev τ d) : St_step τ d := by
  rintro z ⟨z0, z1⟩ j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨C, C1, hC⟩ := h z ⟨z0, z1⟩
  have hm := measurable_modulus₂ (K := K) (d := d)
  have w0 : 0 < 1 - z := by linarith
  have P0 : 0 < 2 / (1 - z) := by positivity
  refine ⟨(C * (2 ^ (d * k) * (2 + 2 ^ (d * k) * 3)) ^ z) ^ (2 / (1 - z)) + 1, ?_, fun f g hf hg => ?_⟩
  · refine ENNReal.add_lt_top.2 ⟨ENNReal.rpow_lt_top_of_nonneg P0.le (ENNReal.mul_ne_top C1.ne (ENNReal.rpow_ne_top_of_nonneg z0.le ?_)), ENNReal.one_lt_top⟩
    finiteness
  rcases eq_or_ne (∫⁻ x, (f x / g x ^ z) ^ (2 / (1 - z)) ∂τ) ∞ with I1 | I1
  · rw [I1, ENNReal.mul_top (by simp)]; exact le_top
  have fin : ∀ᵐ y ∂τ, f y / g y ^ z ≠ ∞ := (ae_lt_top (by fun_prop) I1).mono fun y hy h => by
    rw [h, ENNReal.top_rpow_of_pos P0] at hy; exact lt_irrefl _ hy
  have hp := fun x₀ J0 J1 S mS hS => piece L z0 z1 k hC hf hg fin (x₀ := x₀) J0 J1 (S := S) mS hS
  have hJ := R1_nat (τ := τ) (d := d) k g
  have mJ := R1_meas L ((k + 1 : ℕ) : ℝ) hg
  generalize R1 τ d ((k + 1 : ℕ) : ℝ) g = J at *
  let T : ℕ → Set K := fun i => J ⁻¹' Set.Ico (i : ℝ≥0∞)⁻¹ ∞
  have mT : ∀ i, MeasurableSet (T i) := fun i => mJ measurableSet_Ico
  have mono : Monotone T := fun i i' hi x hx => ⟨le_trans (by gcongr) hx.1, hx.2⟩
  rw [← setLIntegral_eq_of_support_subset (s := ⋃ i, T i), setLIntegral_iUnion_of_directed _ mono.directed_le]
  · refine iSup_le fun i => ?_
    rcases (T i).eq_empty_or_nonempty with e | ⟨x₁, hx₁⟩
    · simp [e]
    have i0 : (0 : ℝ≥0∞) < (i : ℝ≥0∞)⁻¹ := by simp
    have l1 : (i : ℝ≥0∞)⁻¹ ≤ ⨅ x : T i, J x := le_iInf fun x => x.2.1
    have l2 : ⨅ x : T i, J x < ∞ := (iInf_le _ (⟨x₁, hx₁⟩ : T i)).trans_lt hx₁.2
    have l3 : ⨅ x : T i, J x < 2 * ⨅ x : T i, J x := by
      rw [two_mul]; exact ENNReal.lt_add_right l2.ne (i0.trans_le l1).ne'
    obtain ⟨x₀, hx₀⟩ := iInf_lt_iff.1 l3
    refine (hp x₀ (i0.trans_le x₀.2.1).ne' x₀.2.2.ne _ (mT i) fun x hx => ⟨hx₀.le.trans ?_, hx.2.ne⟩).trans (by gcongr; exact le_self_add)
    gcongr
    exact iInf_le _ (⟨x, hx⟩ : T i)
  intro x hx
  have J1 : J x ≠ ∞ := fun e => hx (by simp [e, ENNReal.top_rpow_of_pos z0, ENNReal.zero_rpow_of_pos P0])
  have J0 : J x ≠ 0 := fun e => hx (by
    have : R1 τ d (z * (k + 1 : ℕ)) f x = 0 := by
      rw [hJ, lintegral_eq_zero_iff (by fun_prop)] at e
      rw [R1, lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [e, fin, ae_ne L x] with y h1 h2 h3
      have g0 : g y = 0 := (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ (md_ne_zero_of_ne_zero (sub_ne_zero.2 h3)))
      rw [g0, ENNReal.zero_rpow_of_pos z0] at h2
      have : f y = 0 := by_contra fun h => h2 (ENNReal.div_zero h)
      simp [this]
    beta_reduce
    rw [this, ENNReal.zero_div, ENNReal.zero_rpow_of_pos P0])
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt J0
  exact Set.mem_iUnion.2 ⟨i, hi.le, J1.lt_top⟩
end GeneralLinearForms.KunzeStein
